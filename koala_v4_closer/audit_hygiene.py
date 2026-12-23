"""Strict syntax and Unicode hygiene auditor for koala_v4_closer.

Enforces:
  - 0 float literals, 0 float() calls, 0 ast.Div (true division '/') in all .py files,
  - 0 external third-party imports in all .py files,
  - 0 Unicode em dashes (U+2014) and 0 Unicode en dashes (U+2013) in ALL text files.
"""
import ast
import os
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
ALLOWED_STDLIB = {"ast", "fractions", "functools", "itertools", "math", "operator", "os", "random", "sys"}


def audit_python(path):
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError("Float literal in " + path + ":" + str(node.lineno))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("float() call in " + path + ":" + str(node.lineno))
        if isinstance(node, ast.Div):
            raise AssertionError("True division '/' (ast.Div) in " + path + ":" + str(node.lineno))
        if isinstance(node, ast.Import):
            for alias in node.names:
                mod = alias.name.split(".")[0]
                if mod not in ALLOWED_STDLIB:
                    raise AssertionError("Non-stdlib import " + mod + " in " + path)
        if isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod not in ALLOWED_STDLIB:
                raise AssertionError("Non-stdlib import " + mod + " in " + path)


def audit_dashes(path):
    with open(path, "r", encoding="utf-8") as fh:
        text = fh.read()
    for ch, name in (("\u2014", "em-dash U+2014"), ("\u2013", "en-dash U+2013")):
        idx = text.find(ch)
        if idx != -1:
            line = text[:idx].count("\n") + 1
            raise AssertionError(name + " found in " + path + ":" + str(line))


def main():
    py_count = 0
    txt_count = 0
    for fn in sorted(os.listdir(ROOT)):
        full = os.path.join(ROOT, fn)
        if not os.path.isfile(full):
            continue
        if fn.endswith(".py"):
            audit_python(full)
            audit_dashes(full)
            py_count += 1
            txt_count += 1
        elif fn.endswith((".md", ".sh", ".txt")):
            audit_dashes(full)
            txt_count += 1
    print("HYGIENE_AUDIT_OK py_files=" + str(py_count) + " text_files=" + str(txt_count))


if __name__ == "__main__":
    main()
