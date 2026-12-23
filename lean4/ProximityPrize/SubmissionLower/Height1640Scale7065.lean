import ProximityPrize.SubmissionLower.Finish14Joint
import ProximityPrize.SubmissionLower.BankA
import ProximityPrize.SubmissionLower.Merge03Price
import ProximityPrize.SubmissionLower.Port79_01

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

/-!
Range 1 contact and pricing at 70.65 (`A = 178,808`, `E = 83,336`, `H = 35,599`).

Both Row 3 order-two pole banks use `Bank.first` (`B = 6789, J = 2300, T = 1150`), reusing
the certified `K1_13_4_2_2.bank_bound` (`10,697,571,688,375`), `TrimBank.layer_physical`,
and `Low6969FatQuotient` room counts. A zero-loss `P.H ^ 31` lift embeds the second bank
(`seed <= 19100`) into `secondBox` (`B = 6820`) while preserving the physical cutoff `t`.
Across heights `1 <= h <= 200`, the Sylvester determinant certifies contact order `12841 >= 12800`,
driving the `Solve12Head` surcharge to `0` (`PRICE_CONTACT = 261,855,586,787,903,766`).
-/

namespace Koala7065.Height1640Scale

section LayerFee6789Seed19100
open Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1

private def body6789s19100 (q : ℕ) : ℕ := Koala6971.LayerCard.debitRow (Bank.first).box 8949 19100 0 q
private theorem lay6789s19100block0 : sumN (fun q => body6789s19100 (0 + q)) 56 = 7093340369388 := by decide +kernel
private theorem lay6789s19100block1 : sumN (fun q => body6789s19100 (56 + q)) 56 = 47746123812492 := by decide +kernel
private theorem lay6789s19100block2 : sumN (fun q => body6789s19100 (112 + q)) 56 = 127154797271852 := by decide +kernel
private theorem lay6789s19100block3 : sumN (fun q => body6789s19100 (168 + q)) 56 = 244056709806028 := by decide +kernel
private theorem lay6789s19100block4 : sumN (fun q => body6789s19100 (224 + q)) 56 = 397204630963308 := by decide +kernel
private theorem lay6789s19100block5 : sumN (fun q => body6789s19100 (280 + q)) 56 = 585366750781708 := by decide +kernel
private theorem lay6789s19100block6 : sumN (fun q => body6789s19100 (336 + q)) 56 = 807326679788972 := by decide +kernel
private theorem lay6789s19100block7 : sumN (fun q => body6789s19100 (392 + q)) 56 = 1061883449002572 := by decide +kernel
private theorem lay6789s19100block8 : sumN (fun q => body6789s19100 (448 + q)) 56 = 1347851509929708 := by decide +kernel
private theorem lay6789s19100block9 : sumN (fun q => body6789s19100 (504 + q)) 56 = 1664060734567308 := by decide +kernel
private theorem lay6789s19100block10 : sumN (fun q => body6789s19100 (560 + q)) 56 = 2009356415402028 := by decide +kernel
private theorem lay6789s19100block11 : sumN (fun q => body6789s19100 (616 + q)) 56 = 2382599265410252 := by decide +kernel
private theorem lay6789s19100block12 : sumN (fun q => body6789s19100 (672 + q)) 56 = 2782665418058092 := by decide +kernel
private theorem lay6789s19100block13 : sumN (fun q => body6789s19100 (728 + q)) 56 = 3208446427301388 := by decide +kernel
private theorem lay6789s19100block14 : sumN (fun q => body6789s19100 (784 + q)) 56 = 3658849267585708 := by decide +kernel
private theorem lay6789s19100block15 : sumN (fun q => body6789s19100 (840 + q)) 56 = 4132796333846348 := by decide +kernel
private theorem lay6789s19100block16 : sumN (fun q => body6789s19100 (896 + q)) 56 = 4629225441508332 := by decide +kernel
private theorem lay6789s19100block17 : sumN (fun q => body6789s19100 (952 + q)) 56 = 5147089826486412 := by decide +kernel
private theorem lay6789s19100block18 : sumN (fun q => body6789s19100 (1008 + q)) 56 = 5685358145185068 := by decide +kernel
private theorem lay6789s19100block19 : sumN (fun q => body6789s19100 (1064 + q)) 56 = 6243014474498508 := by decide +kernel
private theorem lay6789s19100block20 : sumN (fun q => body6789s19100 (1120 + q)) 56 = 6818009437930328 := by decide +kernel
private theorem lay6789s19100block21 : sumN (fun q => body6789s19100 (1176 + q)) 56 = 7380881124095794 := by decide +kernel
private theorem lay6789s19100block22 : sumN (fun q => body6789s19100 (1232 + q)) 56 = 7900615080680098 := by decide +kernel
private theorem lay6789s19100block23 : sumN (fun q => body6789s19100 (1288 + q)) 56 = 8376707353742098 := by decide +kernel
private theorem lay6789s19100block24 : sumN (fun q => body6789s19100 (1344 + q)) 56 = 8810268366059650 := by decide +kernel
private theorem lay6789s19100block25 : sumN (fun q => body6789s19100 (1400 + q)) 56 = 9202397525775090 := by decide +kernel
private theorem lay6789s19100block26 : sumN (fun q => body6789s19100 (1456 + q)) 56 = 9554183226395234 := by decide +kernel
private theorem lay6789s19100block27 : sumN (fun q => body6789s19100 (1512 + q)) 56 = 9866702846791378 := by decide +kernel
private theorem lay6789s19100block28 : sumN (fun q => body6789s19100 (1568 + q)) 56 = 10141022751199298 := by decide +kernel
private theorem lay6789s19100block29 : sumN (fun q => body6789s19100 (1624 + q)) 56 = 10378198289219250 := by decide +kernel
private theorem lay6789s19100block30 : sumN (fun q => body6789s19100 (1680 + q)) 56 = 10579273795815970 := by decide +kernel
private theorem lay6789s19100block31 : sumN (fun q => body6789s19100 (1736 + q)) 56 = 10745282591318674 := by decide +kernel
private theorem lay6789s19100block32 : sumN (fun q => body6789s19100 (1792 + q)) 56 = 10877246981421058 := by decide +kernel
private theorem lay6789s19100block33 : sumN (fun q => body6789s19100 (1848 + q)) 56 = 10976178257181298 := by decide +kernel
private theorem lay6789s19100block34 : sumN (fun q => body6789s19100 (1904 + q)) 56 = 11043076695022050 := by decide +kernel
private theorem lay6789s19100block35 : sumN (fun q => body6789s19100 (1960 + q)) 56 = 11078931556730450 := by decide +kernel
private theorem lay6789s19100block36 : sumN (fun q => body6789s19100 (2016 + q)) 56 = 11084721089458114 := by decide +kernel
private theorem lay6789s19100block37 : sumN (fun q => body6789s19100 (2072 + q)) 56 = 11061412525721138 := by decide +kernel
private theorem lay6789s19100block38 : sumN (fun q => body6789s19100 (2128 + q)) 56 = 11009962083400098 := by decide +kernel
private theorem lay6789s19100block39 : sumN (fun q => body6789s19100 (2184 + q)) 56 = 10931314965740050 := by decide +kernel
private theorem lay6789s19100block40 : sumN (fun q => body6789s19100 (2240 + q)) 56 = 10826405361350530 := by decide +kernel
private theorem lay6789s19100block41 : sumN (fun q => body6789s19100 (2296 + q)) 56 = 10699368291820179 := by decide +kernel
private theorem lay6789s19100block42 : sumN (fun q => body6789s19100 (2352 + q)) 56 = 10567676014796012 := by decide +kernel
private theorem lay6789s19100block43 : sumN (fun q => body6789s19100 (2408 + q)) 56 = 10436911430241324 := by decide +kernel
private theorem lay6789s19100block44 : sumN (fun q => body6789s19100 (2464 + q)) 56 = 10307077470696300 := by decide +kernel
private theorem lay6789s19100block45 : sumN (fun q => body6789s19100 (2520 + q)) 56 = 10178174136160940 := by decide +kernel
private theorem lay6789s19100block46 : sumN (fun q => body6789s19100 (2576 + q)) 56 = 10049241010020944 := by decide +kernel
private theorem lay6789s19100block47 : sumN (fun q => body6789s19100 (2632 + q)) 56 = 9919094322961012 := by decide +kernel
private theorem lay6789s19100block48 : sumN (fun q => body6789s19100 (2688 + q)) 56 = 9789799072225844 := by decide +kernel
private theorem lay6789s19100block49 : sumN (fun q => body6789s19100 (2744 + q)) 56 = 9661434446500340 := by decide +kernel
private theorem lay6789s19100block50 : sumN (fun q => body6789s19100 (2800 + q)) 56 = 9534000445784500 := by decide +kernel
private theorem lay6789s19100block51 : sumN (fun q => body6789s19100 (2856 + q)) 56 = 9407497070078324 := by decide +kernel
private theorem lay6789s19100block52 : sumN (fun q => body6789s19100 (2912 + q)) 56 = 9281924319381812 := by decide +kernel
private theorem lay6789s19100block53 : sumN (fun q => body6789s19100 (2968 + q)) 56 = 9157282193694964 := by decide +kernel
private theorem lay6789s19100block54 : sumN (fun q => body6789s19100 (3024 + q)) 56 = 9033570693017780 := by decide +kernel
private theorem lay6789s19100block55 : sumN (fun q => body6789s19100 (3080 + q)) 56 = 8910789817350260 := by decide +kernel
private theorem lay6789s19100block56 : sumN (fun q => body6789s19100 (3136 + q)) 56 = 8788939566692404 := by decide +kernel
private theorem lay6789s19100block57 : sumN (fun q => body6789s19100 (3192 + q)) 56 = 8668019941044212 := by decide +kernel
private theorem lay6789s19100block58 : sumN (fun q => body6789s19100 (3248 + q)) 56 = 8548030940405684 := by decide +kernel
private theorem lay6789s19100block59 : sumN (fun q => body6789s19100 (3304 + q)) 56 = 8428972564776820 := by decide +kernel
private theorem lay6789s19100block60 : sumN (fun q => body6789s19100 (3360 + q)) 56 = 8310844814157620 := by decide +kernel
private theorem lay6789s19100block61 : sumN (fun q => body6789s19100 (3416 + q)) 56 = 8193647688548084 := by decide +kernel
private theorem lay6789s19100block62 : sumN (fun q => body6789s19100 (3472 + q)) 56 = 8077381187948212 := by decide +kernel
private theorem lay6789s19100block63 : sumN (fun q => body6789s19100 (3528 + q)) 56 = 7962045312358004 := by decide +kernel
private theorem lay6789s19100block64 : sumN (fun q => body6789s19100 (3584 + q)) 56 = 7847640061777460 := by decide +kernel
private theorem lay6789s19100block65 : sumN (fun q => body6789s19100 (3640 + q)) 56 = 7734165436206580 := by decide +kernel
private theorem lay6789s19100block66 : sumN (fun q => body6789s19100 (3696 + q)) 56 = 7621621435645364 := by decide +kernel
private theorem lay6789s19100block67 : sumN (fun q => body6789s19100 (3752 + q)) 56 = 7510008060093812 := by decide +kernel
private theorem lay6789s19100block68 : sumN (fun q => body6789s19100 (3808 + q)) 56 = 7399325309551924 := by decide +kernel
private theorem lay6789s19100block69 : sumN (fun q => body6789s19100 (3864 + q)) 56 = 7289573184019700 := by decide +kernel
private theorem lay6789s19100block70 : sumN (fun q => body6789s19100 (3920 + q)) 56 = 7180751683497140 := by decide +kernel
private theorem lay6789s19100block71 : sumN (fun q => body6789s19100 (3976 + q)) 56 = 7072860807984244 := by decide +kernel
private theorem lay6789s19100block72 : sumN (fun q => body6789s19100 (4032 + q)) 56 = 6965900557481012 := by decide +kernel
private theorem lay6789s19100block73 : sumN (fun q => body6789s19100 (4088 + q)) 56 = 6859870931987444 := by decide +kernel
private theorem lay6789s19100block74 : sumN (fun q => body6789s19100 (4144 + q)) 56 = 6754771931503540 := by decide +kernel
private theorem lay6789s19100block75 : sumN (fun q => body6789s19100 (4200 + q)) 56 = 6650603556029300 := by decide +kernel
private theorem lay6789s19100block76 : sumN (fun q => body6789s19100 (4256 + q)) 56 = 6547365805564724 := by decide +kernel
private theorem lay6789s19100block77 : sumN (fun q => body6789s19100 (4312 + q)) 56 = 6445058680109812 := by decide +kernel
private theorem lay6789s19100block78 : sumN (fun q => body6789s19100 (4368 + q)) 56 = 6343682179664564 := by decide +kernel
private theorem lay6789s19100block79 : sumN (fun q => body6789s19100 (4424 + q)) 56 = 6243236304228980 := by decide +kernel
private theorem lay6789s19100block80 : sumN (fun q => body6789s19100 (4480 + q)) 56 = 6143721053803060 := by decide +kernel
private theorem lay6789s19100block81 : sumN (fun q => body6789s19100 (4536 + q)) 56 = 6045136428386804 := by decide +kernel
private theorem lay6789s19100block82 : sumN (fun q => body6789s19100 (4592 + q)) 56 = 5947482427980212 := by decide +kernel
private theorem lay6789s19100block83 : sumN (fun q => body6789s19100 (4648 + q)) 56 = 5850759052583284 := by decide +kernel
private theorem lay6789s19100block84 : sumN (fun q => body6789s19100 (4704 + q)) 56 = 5754966302196020 := by decide +kernel
private theorem lay6789s19100block85 : sumN (fun q => body6789s19100 (4760 + q)) 56 = 5660104176818420 := by decide +kernel
private theorem lay6789s19100block86 : sumN (fun q => body6789s19100 (4816 + q)) 56 = 5566172676450484 := by decide +kernel
private theorem lay6789s19100block87 : sumN (fun q => body6789s19100 (4872 + q)) 56 = 5473171801092212 := by decide +kernel
private theorem lay6789s19100block88 : sumN (fun q => body6789s19100 (4928 + q)) 56 = 5381101550743604 := by decide +kernel
private theorem lay6789s19100block89 : sumN (fun q => body6789s19100 (4984 + q)) 56 = 5289961925404660 := by decide +kernel
private theorem lay6789s19100block90 : sumN (fun q => body6789s19100 (5040 + q)) 56 = 5199752925075380 := by decide +kernel
private theorem lay6789s19100block91 : sumN (fun q => body6789s19100 (5096 + q)) 56 = 5110474549755764 := by decide +kernel
private theorem lay6789s19100block92 : sumN (fun q => body6789s19100 (5152 + q)) 56 = 5022126799445812 := by decide +kernel
private theorem lay6789s19100block93 : sumN (fun q => body6789s19100 (5208 + q)) 56 = 4934709674145524 := by decide +kernel
private theorem lay6789s19100block94 : sumN (fun q => body6789s19100 (5264 + q)) 56 = 4848223173854900 := by decide +kernel
private theorem lay6789s19100block95 : sumN (fun q => body6789s19100 (5320 + q)) 56 = 4762667298573940 := by decide +kernel
private theorem lay6789s19100block96 : sumN (fun q => body6789s19100 (5376 + q)) 56 = 4678042048302644 := by decide +kernel
private theorem lay6789s19100block97 : sumN (fun q => body6789s19100 (5432 + q)) 56 = 4594347423041012 := by decide +kernel
private theorem lay6789s19100block98 : sumN (fun q => body6789s19100 (5488 + q)) 56 = 4511583422789044 := by decide +kernel
private theorem lay6789s19100block99 : sumN (fun q => body6789s19100 (5544 + q)) 56 = 4429750047546740 := by decide +kernel
private theorem lay6789s19100block100 : sumN (fun q => body6789s19100 (5600 + q)) 56 = 4348847297314100 := by decide +kernel
private theorem lay6789s19100block101 : sumN (fun q => body6789s19100 (5656 + q)) 56 = 4268875172091124 := by decide +kernel
private theorem lay6789s19100block102 : sumN (fun q => body6789s19100 (5712 + q)) 56 = 4189833671877812 := by decide +kernel
private theorem lay6789s19100block103 : sumN (fun q => body6789s19100 (5768 + q)) 56 = 4111722796674164 := by decide +kernel
private theorem lay6789s19100block104 : sumN (fun q => body6789s19100 (5824 + q)) 56 = 4034542546480180 := by decide +kernel
private theorem lay6789s19100block105 : sumN (fun q => body6789s19100 (5880 + q)) 56 = 3958292921295860 := by decide +kernel
private theorem lay6789s19100block106 : sumN (fun q => body6789s19100 (5936 + q)) 56 = 3882973921121204 := by decide +kernel
private theorem lay6789s19100block107 : sumN (fun q => body6789s19100 (5992 + q)) 56 = 3808585545956212 := by decide +kernel
private theorem lay6789s19100block108 : sumN (fun q => body6789s19100 (6048 + q)) 56 = 3735127795800884 := by decide +kernel
private theorem lay6789s19100block109 : sumN (fun q => body6789s19100 (6104 + q)) 56 = 3662600670655220 := by decide +kernel
private theorem lay6789s19100block110 : sumN (fun q => body6789s19100 (6160 + q)) 56 = 3591004170519220 := by decide +kernel
private theorem lay6789s19100block111 : sumN (fun q => body6789s19100 (6216 + q)) 56 = 3520338295392884 := by decide +kernel
private theorem lay6789s19100block112 : sumN (fun q => body6789s19100 (6272 + q)) 56 = 3450603045276212 := by decide +kernel
private theorem lay6789s19100block113 : sumN (fun q => body6789s19100 (6328 + q)) 56 = 3381798420169204 := by decide +kernel
private theorem lay6789s19100block114 : sumN (fun q => body6789s19100 (6384 + q)) 56 = 3313924420071860 := by decide +kernel
private theorem lay6789s19100block115 : sumN (fun q => body6789s19100 (6440 + q)) 56 = 3246981044984180 := by decide +kernel
private theorem lay6789s19100block116 : sumN (fun q => body6789s19100 (6496 + q)) 56 = 3180968294906164 := by decide +kernel
private theorem lay6789s19100block117 : sumN (fun q => body6789s19100 (6552 + q)) 56 = 3115886169837812 := by decide +kernel
private theorem lay6789s19100block118 : sumN (fun q => body6789s19100 (6608 + q)) 56 = 3051642405310228 := by decide +kernel
private theorem lay6789s19100block119 : sumN (fun q => body6789s19100 (6664 + q)) 56 = 2986997975661931 := by decide +kernel
private theorem lay6789s19100block120 : sumN (fun q => body6789s19100 (6720 + q)) 56 = 2924788738977007 := by decide +kernel
private theorem lay6789s19100block121 : sumN (fun q => body6789s19100 (6776 + q)) 14 = 721876828479272 := by decide +kernel

theorem layerFee6789_19100 :
    Koala6971.LayerCard.cost (Bank.first).box 140 19100 0 = 762882563229472549 := by
  change sumN body6789s19100 6790 = _
  rw [show (6790 : ℕ) = 6776 + 14 by decide, sumN_add, lay6789s19100block121]
  rw [show (6776 : ℕ) = 6720 + 56 by decide, sumN_add, lay6789s19100block120]
  rw [show (6720 : ℕ) = 6664 + 56 by decide, sumN_add, lay6789s19100block119]
  rw [show (6664 : ℕ) = 6608 + 56 by decide, sumN_add, lay6789s19100block118]
  rw [show (6608 : ℕ) = 6552 + 56 by decide, sumN_add, lay6789s19100block117]
  rw [show (6552 : ℕ) = 6496 + 56 by decide, sumN_add, lay6789s19100block116]
  rw [show (6496 : ℕ) = 6440 + 56 by decide, sumN_add, lay6789s19100block115]
  rw [show (6440 : ℕ) = 6384 + 56 by decide, sumN_add, lay6789s19100block114]
  rw [show (6384 : ℕ) = 6328 + 56 by decide, sumN_add, lay6789s19100block113]
  rw [show (6328 : ℕ) = 6272 + 56 by decide, sumN_add, lay6789s19100block112]
  rw [show (6272 : ℕ) = 6216 + 56 by decide, sumN_add, lay6789s19100block111]
  rw [show (6216 : ℕ) = 6160 + 56 by decide, sumN_add, lay6789s19100block110]
  rw [show (6160 : ℕ) = 6104 + 56 by decide, sumN_add, lay6789s19100block109]
  rw [show (6104 : ℕ) = 6048 + 56 by decide, sumN_add, lay6789s19100block108]
  rw [show (6048 : ℕ) = 5992 + 56 by decide, sumN_add, lay6789s19100block107]
  rw [show (5992 : ℕ) = 5936 + 56 by decide, sumN_add, lay6789s19100block106]
  rw [show (5936 : ℕ) = 5880 + 56 by decide, sumN_add, lay6789s19100block105]
  rw [show (5880 : ℕ) = 5824 + 56 by decide, sumN_add, lay6789s19100block104]
  rw [show (5824 : ℕ) = 5768 + 56 by decide, sumN_add, lay6789s19100block103]
  rw [show (5768 : ℕ) = 5712 + 56 by decide, sumN_add, lay6789s19100block102]
  rw [show (5712 : ℕ) = 5656 + 56 by decide, sumN_add, lay6789s19100block101]
  rw [show (5656 : ℕ) = 5600 + 56 by decide, sumN_add, lay6789s19100block100]
  rw [show (5600 : ℕ) = 5544 + 56 by decide, sumN_add, lay6789s19100block99]
  rw [show (5544 : ℕ) = 5488 + 56 by decide, sumN_add, lay6789s19100block98]
  rw [show (5488 : ℕ) = 5432 + 56 by decide, sumN_add, lay6789s19100block97]
  rw [show (5432 : ℕ) = 5376 + 56 by decide, sumN_add, lay6789s19100block96]
  rw [show (5376 : ℕ) = 5320 + 56 by decide, sumN_add, lay6789s19100block95]
  rw [show (5320 : ℕ) = 5264 + 56 by decide, sumN_add, lay6789s19100block94]
  rw [show (5264 : ℕ) = 5208 + 56 by decide, sumN_add, lay6789s19100block93]
  rw [show (5208 : ℕ) = 5152 + 56 by decide, sumN_add, lay6789s19100block92]
  rw [show (5152 : ℕ) = 5096 + 56 by decide, sumN_add, lay6789s19100block91]
  rw [show (5096 : ℕ) = 5040 + 56 by decide, sumN_add, lay6789s19100block90]
  rw [show (5040 : ℕ) = 4984 + 56 by decide, sumN_add, lay6789s19100block89]
  rw [show (4984 : ℕ) = 4928 + 56 by decide, sumN_add, lay6789s19100block88]
  rw [show (4928 : ℕ) = 4872 + 56 by decide, sumN_add, lay6789s19100block87]
  rw [show (4872 : ℕ) = 4816 + 56 by decide, sumN_add, lay6789s19100block86]
  rw [show (4816 : ℕ) = 4760 + 56 by decide, sumN_add, lay6789s19100block85]
  rw [show (4760 : ℕ) = 4704 + 56 by decide, sumN_add, lay6789s19100block84]
  rw [show (4704 : ℕ) = 4648 + 56 by decide, sumN_add, lay6789s19100block83]
  rw [show (4648 : ℕ) = 4592 + 56 by decide, sumN_add, lay6789s19100block82]
  rw [show (4592 : ℕ) = 4536 + 56 by decide, sumN_add, lay6789s19100block81]
  rw [show (4536 : ℕ) = 4480 + 56 by decide, sumN_add, lay6789s19100block80]
  rw [show (4480 : ℕ) = 4424 + 56 by decide, sumN_add, lay6789s19100block79]
  rw [show (4424 : ℕ) = 4368 + 56 by decide, sumN_add, lay6789s19100block78]
  rw [show (4368 : ℕ) = 4312 + 56 by decide, sumN_add, lay6789s19100block77]
  rw [show (4312 : ℕ) = 4256 + 56 by decide, sumN_add, lay6789s19100block76]
  rw [show (4256 : ℕ) = 4200 + 56 by decide, sumN_add, lay6789s19100block75]
  rw [show (4200 : ℕ) = 4144 + 56 by decide, sumN_add, lay6789s19100block74]
  rw [show (4144 : ℕ) = 4088 + 56 by decide, sumN_add, lay6789s19100block73]
  rw [show (4088 : ℕ) = 4032 + 56 by decide, sumN_add, lay6789s19100block72]
  rw [show (4032 : ℕ) = 3976 + 56 by decide, sumN_add, lay6789s19100block71]
  rw [show (3976 : ℕ) = 3920 + 56 by decide, sumN_add, lay6789s19100block70]
  rw [show (3920 : ℕ) = 3864 + 56 by decide, sumN_add, lay6789s19100block69]
  rw [show (3864 : ℕ) = 3808 + 56 by decide, sumN_add, lay6789s19100block68]
  rw [show (3808 : ℕ) = 3752 + 56 by decide, sumN_add, lay6789s19100block67]
  rw [show (3752 : ℕ) = 3696 + 56 by decide, sumN_add, lay6789s19100block66]
  rw [show (3696 : ℕ) = 3640 + 56 by decide, sumN_add, lay6789s19100block65]
  rw [show (3640 : ℕ) = 3584 + 56 by decide, sumN_add, lay6789s19100block64]
  rw [show (3584 : ℕ) = 3528 + 56 by decide, sumN_add, lay6789s19100block63]
  rw [show (3528 : ℕ) = 3472 + 56 by decide, sumN_add, lay6789s19100block62]
  rw [show (3472 : ℕ) = 3416 + 56 by decide, sumN_add, lay6789s19100block61]
  rw [show (3416 : ℕ) = 3360 + 56 by decide, sumN_add, lay6789s19100block60]
  rw [show (3360 : ℕ) = 3304 + 56 by decide, sumN_add, lay6789s19100block59]
  rw [show (3304 : ℕ) = 3248 + 56 by decide, sumN_add, lay6789s19100block58]
  rw [show (3248 : ℕ) = 3192 + 56 by decide, sumN_add, lay6789s19100block57]
  rw [show (3192 : ℕ) = 3136 + 56 by decide, sumN_add, lay6789s19100block56]
  rw [show (3136 : ℕ) = 3080 + 56 by decide, sumN_add, lay6789s19100block55]
  rw [show (3080 : ℕ) = 3024 + 56 by decide, sumN_add, lay6789s19100block54]
  rw [show (3024 : ℕ) = 2968 + 56 by decide, sumN_add, lay6789s19100block53]
  rw [show (2968 : ℕ) = 2912 + 56 by decide, sumN_add, lay6789s19100block52]
  rw [show (2912 : ℕ) = 2856 + 56 by decide, sumN_add, lay6789s19100block51]
  rw [show (2856 : ℕ) = 2800 + 56 by decide, sumN_add, lay6789s19100block50]
  rw [show (2800 : ℕ) = 2744 + 56 by decide, sumN_add, lay6789s19100block49]
  rw [show (2744 : ℕ) = 2688 + 56 by decide, sumN_add, lay6789s19100block48]
  rw [show (2688 : ℕ) = 2632 + 56 by decide, sumN_add, lay6789s19100block47]
  rw [show (2632 : ℕ) = 2576 + 56 by decide, sumN_add, lay6789s19100block46]
  rw [show (2576 : ℕ) = 2520 + 56 by decide, sumN_add, lay6789s19100block45]
  rw [show (2520 : ℕ) = 2464 + 56 by decide, sumN_add, lay6789s19100block44]
  rw [show (2464 : ℕ) = 2408 + 56 by decide, sumN_add, lay6789s19100block43]
  rw [show (2408 : ℕ) = 2352 + 56 by decide, sumN_add, lay6789s19100block42]
  rw [show (2352 : ℕ) = 2296 + 56 by decide, sumN_add, lay6789s19100block41]
  rw [show (2296 : ℕ) = 2240 + 56 by decide, sumN_add, lay6789s19100block40]
  rw [show (2240 : ℕ) = 2184 + 56 by decide, sumN_add, lay6789s19100block39]
  rw [show (2184 : ℕ) = 2128 + 56 by decide, sumN_add, lay6789s19100block38]
  rw [show (2128 : ℕ) = 2072 + 56 by decide, sumN_add, lay6789s19100block37]
  rw [show (2072 : ℕ) = 2016 + 56 by decide, sumN_add, lay6789s19100block36]
  rw [show (2016 : ℕ) = 1960 + 56 by decide, sumN_add, lay6789s19100block35]
  rw [show (1960 : ℕ) = 1904 + 56 by decide, sumN_add, lay6789s19100block34]
  rw [show (1904 : ℕ) = 1848 + 56 by decide, sumN_add, lay6789s19100block33]
  rw [show (1848 : ℕ) = 1792 + 56 by decide, sumN_add, lay6789s19100block32]
  rw [show (1792 : ℕ) = 1736 + 56 by decide, sumN_add, lay6789s19100block31]
  rw [show (1736 : ℕ) = 1680 + 56 by decide, sumN_add, lay6789s19100block30]
  rw [show (1680 : ℕ) = 1624 + 56 by decide, sumN_add, lay6789s19100block29]
  rw [show (1624 : ℕ) = 1568 + 56 by decide, sumN_add, lay6789s19100block28]
  rw [show (1568 : ℕ) = 1512 + 56 by decide, sumN_add, lay6789s19100block27]
  rw [show (1512 : ℕ) = 1456 + 56 by decide, sumN_add, lay6789s19100block26]
  rw [show (1456 : ℕ) = 1400 + 56 by decide, sumN_add, lay6789s19100block25]
  rw [show (1400 : ℕ) = 1344 + 56 by decide, sumN_add, lay6789s19100block24]
  rw [show (1344 : ℕ) = 1288 + 56 by decide, sumN_add, lay6789s19100block23]
  rw [show (1288 : ℕ) = 1232 + 56 by decide, sumN_add, lay6789s19100block22]
  rw [show (1232 : ℕ) = 1176 + 56 by decide, sumN_add, lay6789s19100block21]
  rw [show (1176 : ℕ) = 1120 + 56 by decide, sumN_add, lay6789s19100block20]
  rw [show (1120 : ℕ) = 1064 + 56 by decide, sumN_add, lay6789s19100block19]
  rw [show (1064 : ℕ) = 1008 + 56 by decide, sumN_add, lay6789s19100block18]
  rw [show (1008 : ℕ) = 952 + 56 by decide, sumN_add, lay6789s19100block17]
  rw [show (952 : ℕ) = 896 + 56 by decide, sumN_add, lay6789s19100block16]
  rw [show (896 : ℕ) = 840 + 56 by decide, sumN_add, lay6789s19100block15]
  rw [show (840 : ℕ) = 784 + 56 by decide, sumN_add, lay6789s19100block14]
  rw [show (784 : ℕ) = 728 + 56 by decide, sumN_add, lay6789s19100block13]
  rw [show (728 : ℕ) = 672 + 56 by decide, sumN_add, lay6789s19100block12]
  rw [show (672 : ℕ) = 616 + 56 by decide, sumN_add, lay6789s19100block11]
  rw [show (616 : ℕ) = 560 + 56 by decide, sumN_add, lay6789s19100block10]
  rw [show (560 : ℕ) = 504 + 56 by decide, sumN_add, lay6789s19100block9]
  rw [show (504 : ℕ) = 448 + 56 by decide, sumN_add, lay6789s19100block8]
  rw [show (448 : ℕ) = 392 + 56 by decide, sumN_add, lay6789s19100block7]
  rw [show (392 : ℕ) = 336 + 56 by decide, sumN_add, lay6789s19100block6]
  rw [show (336 : ℕ) = 280 + 56 by decide, sumN_add, lay6789s19100block5]
  rw [show (280 : ℕ) = 224 + 56 by decide, sumN_add, lay6789s19100block4]
  rw [show (224 : ℕ) = 168 + 56 by decide, sumN_add, lay6789s19100block3]
  rw [show (168 : ℕ) = 112 + 56 by decide, sumN_add, lay6789s19100block2]
  rw [show (112 : ℕ) = 56 + 56 by decide, sumN_add, lay6789s19100block1]
  rw [show (56 : ℕ) = 0 + 56 by decide, sumN_add, lay6789s19100block0]
  rfl

end LayerFee6789Seed19100

section Determinants7065
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i : ℕ) : ℕ := slopeValue 600 47739 894228 i
private def rightHeight (i : ℕ) : ℕ := slopeValue 600 47739 411529 i
private def rowHeight (i : ℕ) : ℕ := slopeValue 600 47739 1305757 i

private theorem rowHeight_le (i j : ℕ) : rowHeight (i + j) ≤ leftHeight i + rightHeight j := by
  have hl : 894228 ≤ 600 * i + 47739 * leftHeight i := by unfold leftHeight slopeValue; omega
  have hr : 411529 ≤ 600 * j + 47739 * rightHeight j := by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum : (∑ i : Fin 11800, leftHeight i.val) = 14721 :=
  sum_trim _ _ 1491 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum : (∑ i : Fin 19100, rightHeight i.val) = 3313 :=
  sum_trim _ _ 686 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum : (∑ i : Fin (11800 + 19100), rowHeight i.val) = 30875 :=
  sum_trim _ _ 2177 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n : ℕ} (j : Fin (m + n)) : ℕ :=
  j.addCases (fun i : Fin m => leftHeight i) (fun i : Fin n => rightHeight i)

theorem resultant_order_7065 {R : Type*} [CommRing R]
    (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 600 * i + 47739 * l < 894228 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 600 * i + 47739 * l < 411529 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 12800 ∣ Polynomial.resultant F G 11800 19100 := by
  have hf : ∀ i, (Polynomial.X : Polynomial R) ^ (leftHeight i) ∣ F.coeff i := by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold leftHeight slopeValue at hl
    omega
  have hg : ∀ i, (Polynomial.X : Polynomial R) ^ (rightHeight i) ∣ G.coeff i := by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold rightHeight slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m := 11800) (n := 19100))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, colHeight, Fin.addCases_left, Set.mem_Icc]
      split_ifs with h
      · have hr := rowHeight_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - leftHeight j.val ≤ rightHeight (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, colHeight, Fin.addCases_right, Set.mem_Icc]
      split_ifs with h
      · have hr := rowHeight_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - rightHeight j.val ≤ leftHeight (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add, rowHeight_sum]
    simp only [colHeight, Fin.addCases_left, Fin.addCases_right, leftHeight_sum, rightHeight_sum]
    decide

end Determinants7065

section Banks7065
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open Koala6971.TrimBank

private theorem firstLayer7065 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 200) :
    Low6969Fat.HasRank27 w P L (Bank.first).box 893145772 1 := by
  let h := P.H.natDegree
  let loss := 895338645 + 310 * h - 893145772
  have room : loss ≤ P0_9_4_1.rawBase .first + 2300 * h := by
    change 895338645 + 310 * h - 893145772 ≤ 5497627 + 2300 * h
    omega
  let W : Window .first h := ⟨loss, 11800, by decide, room⟩
  have rwBase : P0_9_4_1.rawBase .first + 2300 * h - W.loss = 3304754 + 1990 * h := by
    change 5497627 + 2300 * h - (895338645 + 310 * h - 893145772) = _
    omega
  apply layer_physical .first w P L W 310 893145772 1 0 (by decide) (by decide) (by dsimp [W]; decide)
  · change 895338645 + 9089 * h - (895338645 + 310 * h - 893145772) ≤ 893145772 + 8779 * h
    omega
  · change 1 + 262144 * ((11800 + 1) * 10697571688375) + h * Koala6971.LayerCard.cost (Bank.first).box 310 11800 0 ≤
      (11800 + 1) * moment 6789 (P0_9_4_1.rawBase .first + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase, layerFee6789, affine6789]
    change h ≤ 200 at hh
    omega

/-- Zero-loss lift of a `firstBox` source polynomial into `secondBox` via multiplication
by `P.H ^ 31`, preserving physical contact, seed degree `<= 19100`, and cutoff `t`. -/
private theorem lift_first_to_second {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {t : ℕ} {F : PhysicalRow}
    (hS : Source w P L firstBox t F) (hseed : seedDegree F ≤ 19100) :
    Low6969Fat.Source27 w P L secondBox t (MvPolynomial.C (P.H ^ 31) * F) := by
  have hsupp : (MvPolynomial.C (P.H ^ 31) * F).support ⊆ F.support := by
    intro m hm
    apply MvPolynomial.mem_support_iff.mpr
    intro hz
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C_mul, hz, mul_zero])
  have hwt (v : SeedVar → ℕ) :
      (MvPolynomial.C (P.H ^ 31) * F).weightedTotalDegree v ≤ F.weightedTotalDegree v :=
    Finset.sup_mono hsupp
  have hdegOf (i : SeedVar) :
      (MvPolynomial.C (P.H ^ 31) * F).degreeOf i ≤ F.degreeOf i := by
    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_mono hsupp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨(hwt _).trans (hS.1.1.trans (by decide)),
      (hwt _).trans hS.1.2.1,
      (hdegOf _).trans hS.1.2.2.1,
      (hdegOf _).trans hS.1.2.2.2⟩
  · intro a ha
    have haF : a ∈ F.support := hsupp ha
    have hFcut := hS.2.1 a haF
    rw [MvPolynomial.coeff_C_mul]
    have hd : (P.H ^ 31 * F.coeff a).natDegree ≤ 31 * P.H.natDegree + (F.coeff a).natDegree :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
    change (P.H ^ 31 * F.coeff a).natDegree +
      a.sum (fun i e => i.elim 0 (fun j => (131071 + P.H.natDegree - j.val) * e)) ≤
        t + (6820 + 2300) * P.H.natDegree
    change (F.coeff a).natDegree +
      a.sum (fun i e => i.elim 0 (fun j => (131071 + P.H.natDegree - j.val) * e)) ≤
        t + (6789 + 2300) * P.H.natDegree at hFcut
    omega
  · intro i a
    have hshift : backwardShift (embed (node i)) (embed (w i)) (MvPolynomial.C (P.H ^ 31) * F) =
        MvPolynomial.C (P.H ^ 31) * backwardShift (embed (node i)) (embed (w i)) F := by
      unfold backwardShift
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
    rw [hshift, MvPolynomial.coeff_C_mul]
    exact dvd_mul_of_dvd_right (hS.2.2.1 i a) _
  · have hrest : restore P L (MvPolynomial.C (P.H ^ 31) * F) =
        (MvPolynomial.C (K1_13_4.liftX P.H)) ^ 31 * restore P L F := by
      unfold restore
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
      simp only [RingHom.comp_apply, map_pow, K1_13_4.liftX]
      rfl
    rw [hrest]
    have hdiv : (MvPolynomial.C (K1_13_4.liftX P.H)) ^ (6789 + 2300) ∣ restore P L F := hS.2.2.2
    have hexp : secondBox.b + secondBox.j = 31 + (6789 + 2300) := by decide
    rw [hexp, pow_add]
    exact mul_dvd_mul_left _ hdiv
  · exact (hdegOf none).trans hseed

private theorem secondLayer7065 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 200) :
    Low6969Fat.HasRank27 w P L secondBox 893628471 75000000000000000000 := by
  let h := P.H.natDegree
  let loss := 895338645 + 140 * h - 893628471
  have room : loss ≤ P0_9_4_1.rawBase .first + 2300 * h := by
    change 895338645 + 140 * h - 893628471 ≤ 5497627 + 2300 * h
    omega
  let W : Window .first h := ⟨loss, 19100, by decide, room⟩
  have rwBase : P0_9_4_1.rawBase .first + 2300 * h - W.loss = 3787453 + 2160 * h := by
    change 5497627 + 2300 * h - (895338645 + 140 * h - 893628471) = _
    omega
  have hbank := layer_physical .first w P L W 140 893628471 75000000000000000000 0
    (by decide) (by decide) (by dsimp [W]; decide)
    (by change 895338645 + 9089 * h - (895338645 + 140 * h - 893628471) ≤ 893628471 + 8949 * h; omega)
    (by
      change 75000000000000000000 + 262144 * ((19100 + 1) * 10697571688375) +
          h * Koala6971.LayerCard.cost (Bank.first).box 140 19100 0 ≤
        (19100 + 1) * moment 6789 (P0_9_4_1.rawBase .first + 2300 * h - W.loss) 1 (131071 + h) 0
      rw [rwBase, layerFee6789_19100, affine6789]
      change h ≤ 200 at hh
      omega)
  obtain ⟨e, he, hmem⟩ := hbank
  let mulH : PhysicalRow →ₗ[Geom] PhysicalRow := LinearMap.mulLeft Geom (MvPolynomial.C (P.H ^ 31))
  have hinj : Function.Injective mulH := by
    intro p1 p2 hp
    have hne : (MvPolynomial.C (P.H ^ 31) : PhysicalRow) ≠ 0 := by
      intro hz
      have h0 : P.H ^ 31 = 0 := MvPolynomial.C_injective _ _ (hz.trans (map_zero _).symm)
      exact pow_ne_zero 31 P.monic.ne_zero h0
    exact mul_left_cancel₀ hne hp
  refine ⟨fun i => mulH (e i), he.map' mulH (LinearMap.ker_eq_bot.mpr hinj), fun i => ?_⟩
  exact lift_first_to_second (hmem i).1 (hmem i).2

end
end Banks7065

section HeightFactors7065
noncomputable section
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6969Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair toGeneric
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero resultant_taylor_formal)
open Koala6971.HeightContact (seed_motion)
open K1_13_4_4 (FactorsFor factorProduct mixedHasse_zero toGeneric_caps cutoff_sum_le multiples mem_multiples weighted_pow rowMap toGeneric_ne_zero mixedHasse_caps pureEval pureEval_section pure_degree_le caps_of_dvd)
open K1_13_4_4_1 (Exponent polePower weight bank mem_bank boundary below_boundary independent_generic)
open K1_13_4_4_2 (line line_zero line_toGeneric transverse pow_dvd_of_coeff positive_jet_degree)
open Low6969FatFactors (seedSpace mem_seedSpace)
open Low6969FatSlots (topSlots layerSpan layerSpan_caps count_layer capSpace27 mem_capSpace27 toGeneric_caps27)
open Low6969FatQuotient (axisBox axisWeight axis_rank jointSlots joint_rank top_axes)
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators

private def weightAt7065 (cap : ℕ) (a : SeedVar →₀ ℕ) : ℕ :=
  (3 * cap) * a none + 47739 * a.some.degree

private theorem weightAt7065_add (cap : ℕ) (a b : SeedVar →₀ ℕ) :
    weightAt7065 cap (a + b) = weightAt7065 cap a + weightAt7065 cap b := by
  have hd : (a + b).some.degree = a.some.degree + b.some.degree := by
    change ((a + b).some.sum fun _ n => n) = (a.some.sum fun _ n => n) + (b.some.sum fun _ n => n)
    have hs : (a + b).some = a.some + b.some := by ext i; rfl
    rw [hs, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  unfold weightAt7065
  rw [Finsupp.add_apply, hd, Nat.mul_add, Nat.mul_add]
  omega

private def filteredRows7065 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (cap cut : ℕ) : Submodule Geom PhysicalRow :=
  Submodule.span Geom {Q | ∃ t F a, Source27 w P L secondBox t F ∧
    t + weightAt7065 cap a ≤ cut ∧ Q = mixedHasse a F}

private structure CommonPair7065 (F G : GenericRow) where
  fixed : Finset GenericRow
  moving : Finset GenericRow
  pure : Polynomial GenericX
  exponent : GenericRow → ℕ
  left : GenericRow
  right : GenericRow
  pure_ne : pure ≠ 0
  pure_degree : pure.natDegree ≤ 59600
  fixed_kind : ∀ f ∈ fixed, Irreducible f ∧ 0 < jetTotal f ∧ seedDegree f = 0
  moving_kind : ∀ f ∈ moving, Irreducible f ∧ 0 < jetTotal f ∧ 0 < seedDegree f ∧ f.degreeOf (some 2) = 0
  fixed_total : jetTotal (∏ f ∈ fixed, f) ≤ 260
  fixed_index : jetIndex (∏ f ∈ fixed, f) ≤ 73
  moving_total : jetTotal (∏ f ∈ moving, f) ≤ 3
  moving_index : jetIndex (∏ f ∈ moving, f) ≤ 0
  moving_seed : seedDegree (∏ f ∈ moving, f) ≤ 10
  moving_total_seed : jetTotal (∏ f ∈ moving, f) * seedDegree (∏ f ∈ moving, f) ≤ 30
  moving_index_seed : (2 * jetIndex (∏ f ∈ moving, f) + 1) * seedDegree (∏ f ∈ moving, f) ≤ 10
  left_eq : F = (pureSeed pure * (∏ f ∈ fixed, f ^ exponent f) * (∏ f ∈ moving, f ^ exponent f)) * left
  right_eq : G = (pureSeed pure * (∏ f ∈ fixed, f ^ exponent f) * (∏ f ∈ moving, f ^ exponent f)) * right
  left_ne : left ≠ 0
  right_ne : right ≠ 0
  proper : IsRelPrime left right
  left_caps : Caps27 firstBox left
  right_caps : Caps27 secondBox right

private theorem seed_of_dvd7065 {F Q : GenericRow} {cap : ℕ} (hF : F ≠ 0) (hs : seedDegree F ≤ cap)
    (hQ : Q ∣ F) : seedDegree Q ≤ cap := by
  simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
    (MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (none : SeedVar) 1) hQ hF).trans
      (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hs)

private theorem factor_pair7065
    (F G : GenericRow) (hF : F ≠ 0) (hG : G ≠ 0)
    (hFCap : Caps27 firstBox F) (hGCap : Caps27 secondBox G)
    (hfixed : ∀ A, FactorsFor false A → (∀ f ∈ A, f ∣ F ∧ f ∣ G) →
      jetTotal (factorProduct A) ≤ 260 ∧ jetIndex (factorProduct A) ≤ 73)
    (hmoving : ∀ A, FactorsFor true A → (∀ f ∈ A, f ∣ F ∧ f ∣ G) →
      jetTotal (factorProduct A) ≤ 3 ∧ jetIndex (factorProduct A) ≤ 0 ∧
      seedDegree (factorProduct A) ≤ 10 ∧
      jetTotal (factorProduct A) * seedDegree (factorProduct A) ≤ 30 ∧
      (2 * jetIndex (factorProduct A) + 1) * seedDegree (factorProduct A) ≤ 10 ∧
      ∀ f ∈ A, f.degreeOf (some 2) = 0) :
    Nonempty (CommonPair7065 F G) := by
  classical
  let _ : StrongNormalizationMonoid GenericRow :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : GCDMonoid GenericRow := UniqueFactorizationMonoid.toGCDMonoid GenericRow
  let g := gcd F G
  have hg : g ≠ 0 := gcd_ne_zero_of_left hF
  let N := UniqueFactorizationMonoid.normalizedFactors g
  let A := N.toFinset
  let pureFactors := A.filter (fun f => jetTotal f = 0)
  let jetFactors := A.filter (fun f => ¬ jetTotal f = 0)
  let fixed := jetFactors.filter (fun f => seedDegree f = 0)
  let moving := jetFactors.filter (fun f => ¬ seedDegree f = 0)
  let powCount : GenericRow → ℕ := N.count
  let pure : Polynomial GenericX := ∏ f ∈ pureFactors, (pureEval f) ^ powCount f
  have hpure : pureSeed pure = ∏ f ∈ pureFactors, f ^ powCount f := by
    let φ : Polynomial GenericX →+* GenericRow :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X none)
    change φ (∏ f ∈ pureFactors, (pureEval f) ^ powCount f) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun f hf => ?_
    rw [map_pow]
    exact congrArg (fun R => R ^ powCount f) (pureEval_section (Finset.mem_filter.mp hf).2)
  let D := pureSeed pure * (∏ f ∈ fixed, f ^ powCount f) * (∏ f ∈ moving, f ^ powCount f)
  have hD : Associated D g := by
    suffices D = N.prod by
      rw [this]
      exact UniqueFactorizationMonoid.prod_normalizedFactors hg
    change pureSeed pure * (∏ f ∈ fixed, f ^ powCount f) * (∏ f ∈ moving, f ^ powCount f) = _
    rw [hpure, mul_assoc]
    unfold fixed moving
    rw [Finset.prod_filter_mul_prod_filter_not]
    unfold pureFactors jetFactors
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Finset.prod_multiset_count N).symm
  have hDne : D ≠ 0 := ne_zero_of_dvd_ne_zero hg hD.dvd
  obtain ⟨F', hF'⟩ := hD.dvd.trans (gcd_dvd_left F G)
  obtain ⟨G', hG'⟩ := hD.dvd.trans (gcd_dvd_right F G)
  have hl : F' ≠ 0 := right_ne_zero_of_mul (hF' ▸ hF)
  have hr : G' ≠ 0 := right_ne_zero_of_mul (hG' ▸ hG)
  have hrel : IsRelPrime F' G' := by
    intro d hdF hdG
    have hd := (dvd_gcd (hF' ▸ mul_dvd_mul_left D hdF) (hG' ▸ mul_dvd_mul_left D hdG)).trans hD.symm.dvd
    apply isUnit_of_dvd_one
    exact (mul_dvd_mul_iff_left hDne).mp (by simpa only [mul_one] using hd)
  have hcommon (f : GenericRow) (hf : f ∈ A) : f ∣ F ∧ f ∣ G := by
    have hfg : f ∣ g := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hf)
    exact ⟨hfg.trans (gcd_dvd_left F G), hfg.trans (gcd_dvd_right F G)⟩
  have hmake (b : Bool) (B : Finset GenericRow) (hBA : B ⊆ A)
      (hj : ∀ f ∈ B, 0 < jetTotal f)
      (hs : ∀ f ∈ B, if b then 0 < seedDegree f else seedDegree f = 0) : FactorsFor b B := by
    refine ⟨?_, ?_, hj, hs⟩
    · intro f hf q hq hne hassoc
      exact hne (UniqueFactorizationMonoid.mem_normalizedFactors_eq_of_associated
        (Multiset.mem_toFinset.mp (hBA hf)) (Multiset.mem_toFinset.mp (hBA hq)) hassoc)
    · intro f hf
      exact UniqueFactorizationMonoid.irreducible_of_normalized_factor _
        (Multiset.mem_toFinset.mp (hBA hf))
  have hfixedA : fixed ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hmovingA : moving ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hfix := hmake false fixed hfixedA
    (fun _ hf => Nat.pos_of_ne_zero (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2)
    (fun _ hf => (Finset.mem_filter.mp hf).2)
  have hmov := hmake true moving hmovingA
    (fun _ hf => Nat.pos_of_ne_zero (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2)
    (fun _ hf => Nat.pos_of_ne_zero (Finset.mem_filter.mp hf).2)
  obtain ⟨hft, hfi⟩ := hfixed fixed hfix (fun f hf => hcommon f (hfixedA hf))
  obtain ⟨hmt, hmi, hms, hmp, hmq, hlow⟩ := hmoving moving hmov (fun f hf => hcommon f (hmovingA hf))
  have hpureF : pureSeed pure ∣ F := (show pureSeed pure ∣ D from ⟨_, mul_assoc _ _ _⟩).trans ⟨F', hF'⟩
  have hpure_ne : pure ≠ 0 := by
    intro hz; apply hDne; simp [D, hz, pureSeed]
  refine ⟨{
    fixed := fixed
    moving := moving
    pure := pure
    exponent := powCount
    left := F'
    right := G'
    pure_ne := hpure_ne
    pure_degree := (pure_degree_le hF hpureF).trans (hFCap.2.trans (by decide))
    fixed_kind := fun f hf => ⟨hfix.irreducible f hf, hfix.jets f hf, hfix.seed f hf⟩
    moving_kind := fun f hf => ⟨hmov.irreducible f hf, hmov.jets f hf, hmov.seed f hf, hlow f hf⟩
    fixed_total := hft
    fixed_index := hfi
    moving_total := hmt
    moving_index := hmi
    moving_seed := hms
    moving_total_seed := hmp
    moving_index_seed := hmq
    left_eq := hF'
    right_eq := hG'
    left_ne := hl
    right_ne := hr
    proper := hrel
    left_caps := ⟨caps_of_dvd hF hFCap.1 ⟨D, hF'.trans (mul_comm _ _)⟩, seed_of_dvd7065 hF hFCap.2 ⟨D, hF'.trans (mul_comm _ _)⟩⟩
    right_caps := ⟨caps_of_dvd hG hGCap.1 ⟨D, hG'.trans (mul_comm _ _)⟩, seed_of_dvd7065 hG hGCap.2 ⟨D, hG'.trans (mul_comm _ _)⟩⟩
  }⟩

private def bank27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Submodule Geom PhysicalRow := bank w P L t ⊓ seedSpace

private theorem mem_bank27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (t : ℕ) (F : PhysicalRow) : F ∈ bank27 w P L t ↔ Source27 w P L secondBox t F := by
  rw [bank27, Submodule.mem_inf, mem_bank, mem_seedSpace]; rfl

private instance finite27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Module.Finite Geom (bank27 w P L t) :=
  Submodule.finiteDimensional_of_le (inf_le_left : bank27 w P L t ≤ bank w P L t)

private def bankEval27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    bank27 w P L t →ₗ[Geom] (Exponent → Geom) :=
  (boundary P.H.natDegree t).comp (bank27 w P L t).subtype

private theorem kernel_le27 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (t : ℕ) :
    Module.finrank Geom (bankEval27 w P L (t + 1)).ker ≤ Module.finrank Geom (bank27 w P L t) := by
  let f := (bank27 w P L (t + 1)).subtype.comp (bankEval27 w P L (t + 1)).ker.subtype
  have hm (F : (bankEval27 w P L (t + 1)).ker) : f F ∈ bank27 w P L t := by
    obtain ⟨⟨hc, hcut, hphys, hpole⟩, hseed⟩ := (mem_bank27 w P L _ _).mp F.val.property
    have hz : boundary P.H.natDegree (t + 1) F.val.val = 0 := LinearMap.mem_ker.mp F.property
    apply (mem_bank27 w P L _ _).mpr
    refine ⟨⟨hc, fun m hm => ?_, hphys, hpole⟩, hseed⟩
    have h := below_boundary hcut hz m hm
    change ((F.val.val).coeff m).natDegree + weight P.H.natDegree m ≤ t + polePower * P.H.natDegree
    omega
  apply LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict _ hm)
  intro F G he
  exact Subtype.ext (Subtype.ext (congrArg (fun Q : bank27 w P L t => Q.val) he))

private theorem telescope7065 (w : I → K) (Γ : Finset K) (s : K → Polynomial K) (P : PoleData Γ s)
    (L : ResidueChart P) (hr : HasRank27 w P L secondBox 893628471 75000000000000000000) :
    ∃ r : ℕ → ℕ, 75000000000000000000 ≤ ∑ t ∈ Finset.range (893628471 + 1), r t ∧
      ∀ t ≤ 893628471, ∃ e : Fin (r t) → GenericRow,
        LinearIndependent GenericX e ∧ ∀ i, e i ∈ layerSpan w P L t := by
  classical
  let r (t : ℕ) := Module.finrank Geom (bankEval27 w P L t).range
  refine ⟨r, ?_, fun t _ => ?_⟩
  · have hzero : (bankEval27 w P L 0).ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro F hz
      have hsrc := ((mem_bank27 w P L _ _).mp F.property).1
      refine Subtype.ext (K1_13_4_4_1.endpoint Γ s P L F.val (fun m hm => ?_) hsrc.2.2.2)
      simpa only [Nat.zero_add] using below_boundary hsrc.2.1 hz m hm
    have hsum (t : ℕ) : Module.finrank Geom (bank27 w P L t) ≤ ∑ v ∈ Finset.range (t + 1), r v := by
      induction t with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bank27 w P L 0) (V₂ := Exponent → Geom) (bankEval27 w P L 0)
        rw [hzero, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.ge
      | succ t ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bank27 w P L (t + 1)) (V₂ := Exponent → Geom) (bankEval27 w P L (t + 1))
        rw [Finset.sum_range_succ, ← h, add_comm]
        exact Nat.add_le_add (le_trans (kernel_le27 w P L t) ih) le_rfl
    obtain ⟨e, he, hmem⟩ := hr
    have hi : LinearIndependent Geom
        (fun i => (⟨e i, (mem_bank27 w P L _ _).mpr (hmem i)⟩ : bank27 w P L 893628471)) :=
      LinearIndependent.of_comp (bank27 w P L 893628471).subtype he
    exact (by simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank :
      75000000000000000000 ≤ Module.finrank Geom (bank27 w P L 893628471)).trans (hsum 893628471)
  · let b := Module.finBasis Geom (bankEval27 w P L t).range
    choose e he using fun i : Fin (r t) => LinearMap.mem_range.mp (b i).property
    have hsrc (i : Fin (r t)) : Source27 w P L secondBox t (e i).val := (mem_bank27 w P L _ _).mp (e i).property
    refine ⟨fun i => K1_13_4.toGeneric (e i).val,
      independent_generic (fun i => (e i).val) (fun i => (hsrc i).1.2.1) ?_,
      fun i => Submodule.subset_span ⟨(e i).val, hsrc i, rfl⟩⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (bankEval27 w P L t).range.subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => boundary P.H.natDegree t (e i).val) = fun i => (b i).val := funext he
    rwa [heq]

private def reserveCost7065 (moving : Bool) : ℕ := if moving then 600 else 47739
private def layerPower7065 (e t : ℕ) : ℕ := 1 + (893628471 - t) / e

private theorem choose_coordinate7065 {moving : Bool} {A : Finset GenericRow}
    (hA : FactorsFor moving A) {F f : GenericRow} (hF : F ≠ 0) (hcap : Caps secondBox F)
    (hf : f ∈ A) (hd : f ∣ F) :
    ∃ i : SeedVar, (∀ n, weightAt7065 200 (Finsupp.single i n) = n * reserveCost7065 moving) ∧
      ¬ f ∣ (K1_13_4_4_2.line i f).coeff 1 := by
  classical
  cases moving with
  | false =>
    obtain ⟨j, hj⟩ := positive_jet_degree (hA.jets f hf)
    have hjet : jetTotal f ≤ 6820 := (MvPolynomial.weightedTotalDegree_le_of_dvd _ hd hF).trans hcap.1
    have hdeg : f.degreeOf (some j) ≤ jetTotal f :=
      MvPolynomial.degreeOf_le_weightedTotalDegree (fun i : SeedVar => i.elim 0 (fun _ => 1)) (some j) Nat.one_pos f
    refine ⟨some j, ?_, transverse hj (hdeg.trans_lt (hjet.trans_lt (by decide)))⟩
    intro n; simp [weightAt7065, reserveCost7065, mul_comm]
  | true =>
    have hs : 0 < seedDegree f := hA.seed f hf
    have hdeg : seedDegree f ≤ 70000 := by
      simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
        (MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (none : SeedVar) 1) hd hF).trans
          (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hcap.2.2.2)
    refine ⟨none, ?_, transverse hs (hdeg.trans_lt (by decide))⟩
    intro n; simp [weightAt7065, reserveCost7065, mul_comm]

private theorem factor_power7065 (moving : Bool) (A : Finset GenericRow) (F : PhysicalRow) (t : ℕ)
    (hA : FactorsFor moving A) (hcap : Caps secondBox F) (ht : t ≤ 893628471)
    (htest : ∀ f ∈ A, ∀ a, t + weightAt7065 200 a ≤ 893628471 → f ∣ K1_13_4.toGeneric (mixedHasse a F)) :
    factorProduct A ^ layerPower7065 (reserveCost7065 moving) t ∣ K1_13_4.toGeneric F := by
  classical
  by_cases hF : K1_13_4.toGeneric F = 0
  · rw [hF]; exact dvd_zero _
  unfold factorProduct
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro f hf g hg hfg
    refine IsRelPrime.pow ((hA.irreducible f hf).isRelPrime_iff_not_dvd.mpr fun hd =>
      hA.different hf hg hfg ((hA.irreducible f hf).associated_of_dvd (hA.irreducible g hg) hd))
  · intro f hf
    have hdiv : f ∣ K1_13_4.toGeneric F := by
      simpa [weightAt7065, mixedHasse_zero] using htest f hf 0 (by simpa [weightAt7065] using ht)
    obtain ⟨i, hi, hsep⟩ := choose_coordinate7065 hA hF (toGeneric_caps hcap) hf hdiv
    apply pow_dvd_of_coeff (K1_13_4_4_2.line i) (line_zero i)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hA.irreducible f hf)) hsep
    intro a ha
    rw [line_toGeneric]
    apply htest f hf
    rw [hi]
    have ha' : a ≤ (893628471 - t) / reserveCost7065 moving := by unfold layerPower7065 at ha; omega
    have hm := (Nat.mul_le_mul_right (reserveCost7065 moving) ha').trans (Nat.div_mul_le_self _ _)
    omega

private theorem filter_tail7065 {ι : Type*} (sites : Finset ι) (w : ι → ℕ)
    {cap d k : ℕ} (hd : 0 < d) (hk : cap / d ≤ k) :
    (sites.filter (fun x => (k + 1) * d + w x ≤ cap)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have fit := (Finset.mem_filter.mp hx).2
  have above : cap < (k + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  omega

private theorem axis_resource7065 {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {e : ℕ} (he : 0 < e) {r : ℕ → ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hr : 75000000000000000000 ≤ ∑ t ∈ Finset.range (893628471 + 1), r t)
    (hb : ∀ t ≤ 893628471, ∃ u : Fin (r t) → GenericRow, LinearIndependent GenericX u ∧
      ∀ i, u i ∈ layerSpan w P L t)
    (hdvd : ∀ t ≤ 893628471, layerSpan w P L t ≤ multiples (D ^ layerPower7065 e t))
    (v : SeedVar → ℕ) (V : ℕ)
    (hcap : ∀ R : GenericRow, Caps27 secondBox R → R.weightedTotalDegree v ≤ V) :
    75000000000000000000 * D.weightedTotalDegree v ≤ e * ∑ x ∈ axisBox, (V - axisWeight v x) := by
  classical
  let d := D.weightedTotalDegree v
  change 75000000000000000000 * d ≤ _
  by_cases hdZero : d = 0
  · simp [hdZero]
  have positive : 0 < d := Nat.pos_of_ne_zero hdZero
  let q (k : ℕ) := (axisBox.filter (fun x => (k + 1) * d + axisWeight v x ≤ V)).card
  have qtail (k : ℕ) (hk : V / d ≤ k) : q k = 0 := filter_tail7065 axisBox (axisWeight v) positive hk
  have fits : 75000000000000000000 ≤ e * ∑ k ∈ Finset.range (V / d), q k := by
    apply hr.trans
    apply cutoff_sum_le (W := 893628471) (n := V / d) he r q _ qtail
    intro t ht
    simpa only [q, d, layerPower7065, Nat.add_comm 1] using axis_rank hD (hb t ht) (hdvd t ht) v V hcap
  exact R6970LayerMass.degree_budget axisBox (axisWeight v) V d (V / d) e 75000000000000000000 fits

private theorem mixedHasse_seed7065 (a : SeedVar →₀ ℕ) (F : PhysicalRow)
    (hs : seedDegree F ≤ 19100) : seedDegree (mixedHasse a F) ≤ 19100 := by
  classical
  simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
    (K1_13_4_4.mixedHasse_weightedDegree_le (Pi.single (none : SeedVar) 1) a F).trans
      (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hs)

private theorem necessary_caps7065 {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {Q : PhysicalRow} (hQ : Q ∈ filteredRows7065 w P L 200 893628471) :
    Caps27 secondBox (K1_13_4.toGeneric Q) := by
  have hle : filteredRows7065 w P L 200 893628471 ≤ ((capSpace27 secondBox).restrictScalars Geom).comap rowMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, F, a, hF, _, rfl⟩
    exact mem_capSpace27.mpr (toGeneric_caps27 ⟨mixedHasse_caps a F hF.1.1, mixedHasse_seed7065 a F hF.2⟩)
  exact mem_capSpace27.mp (hle hQ)

private theorem select_row7065 {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {F : PhysicalRow} (hF : F ≠ 0) (hr : HasRank27 w P L secondBox 893628471 75000000000000000000) :
    ∃ G, G ∈ filteredRows7065 w P L 200 893628471 ∧ G ≠ 0 ∧
      ∀ f : GenericRow, Irreducible f → f ∣ K1_13_4.toGeneric F → f ∣ K1_13_4.toGeneric G →
        ∀ Q ∈ filteredRows7065 w P L 200 893628471, f ∣ K1_13_4.toGeneric Q := by
  classical
  let N := filteredRows7065 w P L 200 893628471
  let _ : StrongNormalizationMonoid GenericRow :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let bad := (UniqueFactorizationMonoid.normalizedFactors (K1_13_4.toGeneric F)).toFinset.filter
    (fun f => ∃ Q ∈ N, ¬ f ∣ K1_13_4.toGeneric Q)
  let sub : Option ↥bad → Submodule Geom N
    | none => ⊥
    | some f => ((multiples f.val).restrictScalars Geom).comap (rowMap.comp N.subtype)
  have hproper (i : Option ↥bad) : sub i ≠ ⊤ := by
    cases i with
    | none =>
      obtain ⟨e, he, hs⟩ := hr
      let idx0 : Fin 75000000000000000000 := ⟨0, by decide⟩
      have hmem : e idx0 ∈ N := Submodule.subset_span
        ⟨893628471, e idx0, 0, hs idx0, by simp [weightAt7065], (mixedHasse_zero _).symm⟩
      intro h
      have hm : (⟨e idx0, hmem⟩ : N) ∈ sub none := h ▸ Submodule.mem_top
      exact he.ne_zero idx0 (congrArg (fun Q : N => Q.val) ((Submodule.mem_bot Geom).mp hm))
    | some f =>
      obtain ⟨Q, hQ, hnd⟩ := (Finset.mem_filter.mp f.property).2
      intro h
      have hm : (⟨Q, hQ⟩ : N) ∈ sub (some f) := h ▸ Submodule.mem_top
      exact hnd (mem_multiples.mp hm)
  obtain ⟨G, hG⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (ι := Option ↥bad) (K := Geom) (M := N) sub hproper
  refine ⟨G.val, G.property, ?_, fun f hf hdf hdg Q hQ => ?_⟩
  · intro h; exact hG none ((Submodule.mem_bot Geom).mpr (Subtype.ext h))
  · by_contra hn
    obtain ⟨p, hp, hassoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd (toGeneric_ne_zero hF) hf hdf
    have hp' : p ∈ bad := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr hp, Q, hQ, fun h => hn (hassoc.dvd_iff_dvd_left.mpr h)⟩
    exact hG (some ⟨p, hp'⟩) (mem_multiples.mpr (hassoc.dvd_iff_dvd_left.mp hdg))

private theorem layer_divides7065 {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {moving : Bool} {A : Finset GenericRow} (hA : FactorsFor moving A)
    (hcommon : ∀ f ∈ A, ∀ Q ∈ filteredRows7065 w P L 200 893628471, f ∣ K1_13_4.toGeneric Q)
    {t : ℕ} (ht : t ≤ 893628471) :
    layerSpan w P L t ≤ multiples (factorProduct A ^ layerPower7065 (reserveCost7065 moving) t) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨F, hF, rfl⟩
  apply mem_multiples.mpr (factor_power7065 moving A F t hA hF.1.1 ht ?_)
  intro f hf a ha
  exact hcommon f hf _ (Submodule.subset_span ⟨t, F, a, hF, ha, rfl⟩)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem topSum7065 :
    (∑ k ∈ Finset.range 1150, Koala6971.HeightFactors.mixedCost 0 2 1 (1 + k)) ≤ 54156843732223125 := by
  rw [← Contact83TaperBudget.sumRange_eq]
  decide +kernel

private theorem mixed_exclusion7065 {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {r : ℕ → ℕ} {A : Finset GenericRow} (hA : FactorsFor true A)
    (hr : 75000000000000000000 ≤ ∑ t ∈ Finset.range (893628471 + 1), r t)
    (hb : ∀ t ≤ 893628471, ∃ v : Fin (r t) → GenericRow,
      LinearIndependent GenericX v ∧ ∀ i, v i ∈ layerSpan w P L t)
    (hdvd : ∀ t ≤ 893628471,
      layerSpan w P L t ≤ multiples (factorProduct A ^ layerPower7065 600 t)) :
    ∀ f ∈ A, f.degreeOf (some 2) = 0 := by
  classical
  have hprod_ne : factorProduct A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f hf => (hA.irreducible f hf).ne_zero
  let v : SeedVar → ℕ := Pi.single (some 2) 1
  have hzero : (factorProduct A).weightedTotalDegree v = 0 := by
    by_contra hn
    have hp : 0 < seedDegree (factorProduct A) := by
      obtain ⟨f, hf⟩ : A.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hn
        simp [factorProduct, MvPolynomial.weightedTotalDegree] at hn
      exact (hA.seed f hf).trans_le (by
        simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle, id, factorProduct] using
          MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (none : SeedVar) 1)
            (Finset.dvd_prod_of_mem id hf) hprod_ne)
    obtain ⟨ht, hj⟩ := top_axes hprod_ne
      (by simpa only [v, MvPolynomial.weightedTotalDegree_piSingle] using Nat.pos_of_ne_zero hn)
    have cmp (t : ℕ) (he : t ≤ 893628471) :
        r t ≤ Koala6971.HeightFactors.mixedCost 0 2 1 (1 + (893628471 - t) / 600) := by
      let n := layerPower7065 600 t
      change r t ≤ jointSlots (n * 2 / 2) (min 4520 (n * 0)) (n * 1)
      refine joint_rank (n := n) hprod_ne (hb t he) (hdvd t he) ?_ ?_
        (Nat.mul_le_mul_left n hp) (min_le_left _ _)
      · have := Nat.mul_le_mul_left n ht; dsimp only [n] at *; omega
      · have := Nat.mul_le_mul_left n hj; dsimp only [n] at *; omega
    have fit := cutoff_sum_le (W := 893628471) (n := 1150) (by decide : 0 < 600)
      r (fun k => Koala6971.HeightFactors.mixedCost 0 2 1 (1 + k)) cmp
      (fun k hk => by simp [Koala6971.HeightFactors.mixedCost, jointSlots, show 1151 - (1 + k) = 0 by omega])
    have htop : 600 * 54156843732223125 < 75000000000000000000 := by decide
    exact (not_le_of_gt htop) (hr.trans (fit.trans (Nat.mul_le_mul_left _ topSum7065)))
  intro f hf
  have h := (MvPolynomial.weightedTotalDegree_le_of_dvd v (Finset.dvd_prod_of_mem id hf) hprod_ne).trans_eq hzero
  simpa only [v, MvPolynomial.weightedTotalDegree_piSingle, Nat.le_zero, id] using h

private theorem total_room7065 :
    (∑ x ∈ axisBox, (6820 - axisWeight Low6969FatQuotient.totalAxis x)) = 409629755826859185 := by
  rw [Low6969FatQuotient.sum_axisBox]
  simp only [Low6969FatQuotient.total_axisWeight, R6970FatMoments2297.with_seed, R6970FatMoments2297.total_room]

private theorem index_room7065 :
    (∑ x ∈ axisBox, (2300 - axisWeight Low6969FatQuotient.indexAxis x)) = 115631585378675925 := by
  rw [Low6969FatQuotient.sum_axisBox]
  simp only [Low6969FatQuotient.index_axisWeight, R6970FatMoments2297.with_seed, R6970FatMoments2297.index_room]

private theorem seed_room7065 :
    (∑ x ∈ axisBox, (19100 - axisWeight Low6969FatQuotient.seedAxis x)) = 1370470749681553050 := by
  rw [Low6969FatQuotient.sum_axisBox]
  simpa only [Low6969FatQuotient.seed_axisWeight, R6970FatMoments.sumJets] using R6970FatMoments2297.seed_room

private theorem select7065 (w : I → K) (Γ : Finset K) (s : K → Polynomial K)
    (P : PoleData Γ s) (L : ResidueChart P) (F : PhysicalRow) (hF : F ≠ 0)
    (hFCaps : Caps27 firstBox F) (hRank : HasRank27 w P L secondBox 893628471 75000000000000000000) :
    ∃ G, G ∈ filteredRows7065 w P L 200 893628471 ∧
      Nonempty (CommonPair7065 (K1_13_4.toGeneric F) (K1_13_4.toGeneric G)) := by
  classical
  obtain ⟨r, hr, hb⟩ := telescope7065 w Γ s P L hRank
  obtain ⟨G, hG, hGne, hchoose⟩ := select_row7065 hF hRank
  have hdiv (moving : Bool) (A : Finset GenericRow) (hA : FactorsFor moving A)
      (hcomm : ∀ f ∈ A, f ∣ K1_13_4.toGeneric F ∧ f ∣ K1_13_4.toGeneric G) :
      ∀ t ≤ 893628471, layerSpan w P L t ≤
        multiples (factorProduct A ^ layerPower7065 (reserveCost7065 moving) t) :=
    fun _ ht => layer_divides7065 hA
      (fun f hf => hchoose f (hA.irreducible f hf) (hcomm f hf).1 (hcomm f hf).2) ht
  have hbound (moving : Bool) (A : Finset GenericRow) (hA : FactorsFor moving A)
      (hcomm : ∀ f ∈ A, f ∣ K1_13_4.toGeneric F ∧ f ∣ K1_13_4.toGeneric G)
      (v : SeedVar → ℕ) (V : ℕ)
      (hc : ∀ R : GenericRow, Caps27 secondBox R → R.weightedTotalDegree v ≤ V) :
      75000000000000000000 * (factorProduct A).weightedTotalDegree v ≤
        reserveCost7065 moving * ∑ x ∈ axisBox, (V - axisWeight v x) :=
    axis_resource7065 (by cases moving <;> decide)
      (Finset.prod_ne_zero_iff.mpr fun f hf => (hA.irreducible f hf).ne_zero)
      hr hb (hdiv moving A hA hcomm) v V hc
  have hbcap (R : GenericRow) (h : Caps27 secondBox R) :
      R.weightedTotalDegree Low6969FatQuotient.totalAxis ≤ 6820 := h.1.1
  have hjcap (R : GenericRow) (h : Caps27 secondBox R) :
      R.weightedTotalDegree Low6969FatQuotient.indexAxis ≤ 2300 := h.1.2.1
  have hscap (R : GenericRow) (h : Caps27 secondBox R) :
      R.weightedTotalDegree Low6969FatQuotient.seedAxis ≤ 19100 := by
    rw [Low6969FatQuotient.seedAxis, MvPolynomial.weightedTotalDegree_piSingle]; exact h.2
  refine ⟨G, hG, factor_pair7065 _ _ (toGeneric_ne_zero hF) (toGeneric_ne_zero hGne)
    (toGeneric_caps27 hFCaps) (necessary_caps7065 hG) ?_ ?_⟩
  · intro A hA hcomm
    have hbt := hbound false A hA hcomm _ _ hbcap
    have hji := hbound false A hA hcomm _ _ hjcap
    rw [total_room7065] at hbt
    rw [index_room7065] at hji
    change 75000000000000000000 * jetTotal (factorProduct A) ≤ 47739 * 409629755826859185 at hbt
    change 75000000000000000000 * jetIndex (factorProduct A) ≤ 47739 * 115631585378675925 at hji
    have ht := Nat.lt_of_mul_lt_mul_left (hbt.trans_lt (by decide : 47739 * 409629755826859185 < 75000000000000000000 * 261))
    have hj := Nat.lt_of_mul_lt_mul_left (hji.trans_lt (by decide : 47739 * 115631585378675925 < 75000000000000000000 * 74))
    exact ⟨by omega, by omega⟩
  · intro A hA hcomm
    have hbt := hbound true A hA hcomm _ _ hbcap
    have hji := hbound true A hA hcomm _ _ hjcap
    have hse := hbound true A hA hcomm _ _ hscap
    rw [total_room7065] at hbt
    rw [index_room7065] at hji
    rw [seed_room7065, Low6969FatQuotient.seedAxis, MvPolynomial.weightedTotalDegree_piSingle] at hse
    change 75000000000000000000 * jetTotal (factorProduct A) ≤ 600 * 409629755826859185 at hbt
    change 75000000000000000000 * jetIndex (factorProduct A) ≤ 600 * 115631585378675925 at hji
    change 75000000000000000000 * seedDegree (factorProduct A) ≤ 600 * 1370470749681553050 at hse
    have ht := Nat.lt_of_mul_lt_mul_left (hbt.trans_lt (by decide : 600 * 409629755826859185 < 75000000000000000000 * 4))
    have hj := Nat.lt_of_mul_lt_mul_left (hji.trans_lt (by decide : 600 * 115631585378675925 < 75000000000000000000 * 1))
    have hs := Nat.lt_of_mul_lt_mul_left (hse.trans_lt (by decide : 600 * 1370470749681553050 < 75000000000000000000 * 11))
    have hseed : seedDegree (factorProduct A) ≤ 10 := by omega
    have hbt' : jetTotal (factorProduct A) * seedDegree (factorProduct A) ≤ 30 :=
      (Nat.mul_le_mul (show jetTotal (factorProduct A) ≤ 3 by omega) hseed).trans (by decide)
    have hji' : (2 * jetIndex (factorProduct A) + 1) * seedDegree (factorProduct A) ≤ 10 :=
      (Nat.mul_le_mul (show 2 * jetIndex (factorProduct A) + 1 ≤ 1 by omega) hseed).trans (by decide)
    exact ⟨by omega, by omega, by omega, hbt', hji', mixed_exclusion7065 hA hr hb (hdiv true A hA hcomm)⟩

private def OrderAtHeight7065 (cap : ℕ) (F : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ) : Prop :=
  ∀ a ∈ (K1_13_4.translate (atPoint z y) F).support, d ≤ weightAt7065 cap a

private theorem orderAtHeight7065_iff_coeff {cap d : ℕ} {F : GenericRow} {z : GenericX}
    {y : Fin 3 → GenericX} :
    OrderAtHeight7065 cap F z y d ↔
      ∀ a, weightAt7065 cap a < d → (K1_13_4.translate (atPoint z y) F).coeff a = 0 := by
  constructor
  · intro h a ha
    by_contra hne
    exact (Nat.not_lt_of_ge (h a (MvPolynomial.mem_support_iff.mpr hne))) ha
  · intro h a ha
    by_contra! hlt
    exact (MvPolynomial.mem_support_iff.mp ha) (h a hlt)

private theorem mixedHasse_order7065 {cap d : ℕ} {F : PhysicalRow} {z : GenericX}
    {y : Fin 3 → GenericX} (a : SeedVar →₀ ℕ)
    (hF : OrderAtHeight7065 cap (K1_13_4.toGeneric F) z y (d + weightAt7065 cap a)) :
    OrderAtHeight7065 cap (K1_13_4.toGeneric (mixedHasse a F)) z y d := by
  apply orderAtHeight7065_iff_coeff.mpr
  intro b hb
  have hlt : weightAt7065 cap (a + b) < d + weightAt7065 cap a := by rw [weightAt7065_add]; omega
  have hz := orderAtHeight7065_iff_coeff.mp hF _ hlt
  rw [← partial_eq_mixedHasse, K1_13_4.toGeneric, map_partial, translate_partial]
  exact coeff_partial_eq_zero _ _ _ hz

private def Bounded7065 (F : Polynomial (Polynomial Geom)) (b : ℕ) : Prop :=
  ∀ j, (F.coeff j).natDegree ≤ b + 47739 * j

private theorem bounded7065_mul {F G : Polynomial (Polynomial Geom)} {a b : ℕ}
    (hF : Bounded7065 F a) (hG : Bounded7065 G b) : Bounded7065 (F * G) (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum, Nat.mul_add]; omega

private theorem bounded7065_C (f : Polynomial Geom) {a : ℕ} (hf : f.natDegree ≤ a) :
    Bounded7065 (Polynomial.C f) a := by
  intro j; by_cases h : j = 0 <;> simp [Polynomial.coeff_C, h, hf]

private theorem bounded7065_prod {ι : Type*} (A : Finset ι)
    (f : ι → Polynomial (Polynomial Geom)) (b : ι → ℕ) (hf : ∀ i ∈ A, Bounded7065 (f i) (b i)) :
    Bounded7065 (∏ i ∈ A, f i) (∑ i ∈ A, b i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded7065_C (1 : Polynomial Geom) (a := 0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded7065_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem bounded7065_pow {f : Polynomial (Polynomial Geom)} {b : ℕ}
    (hf : Bounded7065 f b) (n : ℕ) : Bounded7065 (f ^ n) (b * n) := by
  induction n with
  | zero => simpa using bounded7065_C (1 : Polynomial Geom) (a := 0) (by simp)
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact bounded7065_mul ih hf

private theorem line_degree_7065 (Q : Row 3) (T U : Polynomial Geom) (t : ℕ)
    (hQ : RawCut t Q) (hT : T.natDegree ≤ 131071) (hU : U.natDegree ≤ 178810)
    (j : ℕ) : ((P0_9_4.line Q T U).coeff j).natDegree ≤ t + 47739 * j := by
  let b (i : Fin 3) : ℕ := 131071 - i.val
  let F (i : Fin 3) : Polynomial (Polynomial Geom) :=
    Polynomial.C (K1_13.jet T i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i : Fin 3) : Bounded7065 (F i) (b i) := by
    intro k
    have ht : (K1_13.jet T i).natDegree ≤ b i :=
      (natDegree_hasseDeriv_le T i.val).trans (Nat.sub_le_sub_right hT _)
    have hu : (K1_13.jet U i).natDegree ≤ b i + 47739 := by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi := i.isLt
      change 178810 - i.val ≤ (131071 - i.val) + 47739
      omega
    change ((F i).coeff k).natDegree ≤ b i + 47739 * k
    rw [show F i = _ from rfl, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    by_cases h0 : k = 0
    · simpa [h0] using ht
    · by_cases h1 : k = 1
      · simpa [h1] using hu
      · simp [h0, h1]
  unfold P0_9_4.line
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  have hterm := bounded7065_mul (bounded7065_C (Q.coeff a) le_rfl)
    (bounded7065_prod a.support (fun i => F i ^ a i) (fun i => b i * a i)
      (fun i _ => bounded7065_pow (hF i) (a i))) j
  exact hterm.trans (Nat.add_le_add_right (hQ a ha) _)

private theorem raw_locator_order_7065 (w : I → K) (H res T : Polynomial Geom) (t k : ℕ) (Q : Row 3)
    (hT : T.natDegree ≤ 131071)
    (hhits : ∃ A : Finset I, 178808 ≤ A.card ∧
      ∀ i ∈ A, (H * T + res).eval (embed (node i)) = embed (w i))
    (hc : RawContact 5000 w H res Q) (hQ : RawCut t Q)
    (hcut : t + 47739 * k < 5000 * 178808) :
    LowerOrder (MvPolynomial.map inclX Q) (trajectory T) (k + 1) := by
  classical
  obtain ⟨B, hB, hhits⟩ := hhits
  obtain ⟨A, hAB, hA⟩ := Finset.exists_subset_card_eq hB
  let x (i : I) := embed (node i)
  have ho : OrderAt Q T (k + 1) := by
    apply order_of_locator_lines Q T (locator x A) (locator_monic x A).ne_zero
    intro V hV j hj
    let L := locator x A
    let U := L * V
    have hU : U.natDegree ≤ 178810 :=
      natDegree_mul_le.trans (by rw [locator_natDegree, hA]; omega)
    have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
        (Polynomial.X - C (x i)) ^ 5000 ∣ (P0_9_4.line Q T U).eval (C c) := by
      rw [eval_line]
      apply hc i
      have hL : L.eval (x i) = 0 := locator_eval_zero x A i hi
      have hU0 : U.eval (x i) = 0 := by simp [U, hL]
      have ht : (T + c • U).eval (x i) = T.eval (x i) := by simp [eval_smul, hU0]
      change (H * (T + c • U) + res).eval (x i) = _
      rw [eval_add, eval_mul, ht, ← eval_mul, ← eval_add]
      exact hhits i (hAB hi)
    have hx : Function.Injective x := (RingHom.injective embed).comp IRSProfile.domain.injective
    apply K1_11.eq_zero_of_many_contacts A x hx 5000
    · exact fun i hi => coeff_contact _ _ _ (hcontact i hi) j
    · rw [hA]
      exact (line_degree_7065 Q T U t hQ hT hU j).trans_lt (by omega)
  intro a
  rw [translate_map]
  intro ha
  exact ho a (MvPolynomial.support_map_subset _ _ ha)

private theorem source_order_7065 {cap : ℕ} {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hw : ∀ γ ∈ Γ, ∃ T : Finset I, 178808 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (node i) = w i)
    (P : PoleData Γ s) (L : ResidueChart P)
    {box t F} (hF : Source w P L box t F) {γ} (hγ : γ ∈ Γ)
    (hh : P.H.natDegree ≤ cap) {d : ℕ} (hd : t + d ≤ 5000 * 178808) :
    OrderAtHeight7065 cap (K1_13_4.toGeneric F) (inclConst (P.z γ)) (trajectory (extend (s γ))) d := by
  set z := inclConst (P.z γ)
  set y := trajectory (extend (s γ))
  apply orderAtHeight7065_iff_coeff.mpr
  intro m hm
  let a : SeedVar →₀ ℕ := Finsupp.single none (m none)
  let b : SeedVar →₀ ℕ := m.some.optionElim 0
  have hab : a + b = m := by ext i; cases i <;> simp [a, b]
  have hdis : ∀ i, i ∉ a.support ∨ i ∉ b.support := by
    intro i; cases i <;> simp [a, b, Finsupp.mem_support_iff]
  have hlt : t + (3 * cap) * m none + 47739 * m.some.degree < 5000 * 178808 := by
    change (3 * cap) * m none + 47739 * m.some.degree < d at hm
    omega
  have hD := seed_motion w P L hh box t F hF (m none)
  let res := residueAt L.numerator L.denominator (P.z γ)
  obtain ⟨Q, hQ, hrestore⟩ := K1_13_4_3_2.proof w Γ s P L _ _ _ hD γ hγ
  obtain ⟨T, hT, hST⟩ := L.quotient γ hγ
  change extend (s γ) = P.H * T + res at hST
  obtain ⟨A, hA, hhits⟩ := hw γ hγ
  have hhit : ∃ B : Finset I, 178808 ≤ B.card ∧
      ∀ i ∈ B, (P.H * T + res).eval (embed (node i)) = embed (w i) := by
    refine ⟨A, hA, fun i hi => ?_⟩
    rw [← hST, extend, Polynomial.eval_map, Polynomial.eval₂_at_apply, hhits i hi]
  have hcontact := rawContact_of_restore 5000 w P.H res (P.z γ) (box.b + box.j) _ Q
    P.nodes hD.2.2.1 hrestore
  have ho_raw := raw_locator_order_7065 w P.H res T _ m.some.degree Q hT hhit hcontact hQ hlt
  have ho : LowerOrder (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F))) y (m.some.degree + 1) := by
    rw [show y = trajectory (P.H * T + res) by rw [← hST]]
    exact trueOrder_of_raw P.H res T (P.z γ) (box.b + box.j) (m.some.degree + 1) _ Q
      P.monic.ne_zero hrestore ho_raw
  have hc := coeff_eq_zero_of_lowerOrder ho m.some (Nat.lt_succ_self _)
  change (K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F)))).coeff m.some = 0 at hc
  have hmap :
      K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F))) =
        MvPolynomial.C (inclX (P.H ^ (3 * m none))) *
          K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (mixedHasse a F))) := by
    simp [clearedSeed, K1_13_4.toGeneric, a, atSeed, K1_13_4.translate]
  rw [hmap, MvPolynomial.coeff_C_mul] at hc
  have hn : inclX (P.H ^ (3 * m none)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericX)).mpr (pow_ne_zero _ P.monic.ne_zero)
  have hcoef := (mul_eq_zero.mp hc).resolve_left hn
  rw [translate_atSeed, coeff_atSeed_zero, ← partial_eq_mixedHasse, K1_13_4.toGeneric, map_partial,
    translate_partial] at hcoef
  change (hasse a (K1_13_4.translate (atPoint z y) (K1_13_4.toGeneric F))).coeff b = 0 at hcoef
  rw [coeff_partial_eq_of_disjoint _ _ _ hdis, hab] at hcoef
  exact hcoef

private theorem filtered_order_7065 {cap cut d : ℕ} {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hw : ∀ γ ∈ Γ, ∃ T : Finset I, 178808 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (node i) = w i)
    (P : PoleData Γ s) (L : ResidueChart P) (hh : P.H.natDegree ≤ cap)
    (bound : cut + d ≤ 5000 * 178808) (G : PhysicalRow)
    (hG : G ∈ filteredRows7065 w P L cap cut) {γ} (hγ : γ ∈ Γ) :
    OrderAtHeight7065 cap (K1_13_4.toGeneric G) (inclConst (P.z γ)) (trajectory (extend (s γ))) d := by
  change G ∈ Submodule.span Geom _ at hG
  induction hG using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨t, F, a, hF, ht, rfl⟩ := hQ
    apply mixedHasse_order7065
    exact source_order_7065 hw P L hF.1 hγ hh (by omega)
  | zero => exact orderAtHeight7065_iff_coeff.mpr (fun _ _ => by simp [K1_13_4.toGeneric])
  | add Q R _ _ hQ hR =>
    exact orderAtHeight7065_iff_coeff.mpr (fun a ha => by
      simp only [K1_13_4.toGeneric, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact (congrArg₂ (· + ·) (orderAtHeight7065_iff_coeff.mp hQ a ha)
        (orderAtHeight7065_iff_coeff.mp hR a ha)).trans (add_zero 0))
  | smul c Q _ hQ =>
    apply orderAtHeight7065_iff_coeff.mpr
    intro a ha
    have hsmul : c • Q = MvPolynomial.C (Polynomial.C c) * Q := by rw [Algebra.smul_def]; rfl
    rw [hsmul]
    simp only [K1_13_4.toGeneric, map_mul, MvPolynomial.map_C, K1_13_4.translate, MvPolynomial.eval₂Hom_C,
      MvPolynomial.coeff_C_mul]
    exact mul_eq_zero.mpr (Or.inr (orderAtHeight7065_iff_coeff.mp hQ a ha))

private theorem mixedWeight7065_pos {cap : ℕ} (positive : 0 < 3 * cap) {a : SeedVar →₀ ℕ} (ha : a ≠ 0) :
    0 < weightAt7065 cap a := by
  by_contra! h
  change (3 * cap) * a none + 47739 * a.some.degree ≤ 0 at h
  have hn : a none = 0 := by
    by_contra hn; have := Nat.mul_pos positive (Nat.pos_of_ne_zero hn); omega
  have hd : a.some.degree = 0 := by omega
  have hs := (Finsupp.degree_eq_zero_iff _).mp hd
  apply ha; ext i; cases i with
  | none => simpa using hn
  | some i => simpa using DFunLike.congr_fun hs i

private theorem order7065_cancel_coeff {cap : ℕ} (positive : 0 < 3 * cap) (A B : GenericRow) (d : ℕ)
    (hA : A.coeff 0 ≠ 0) (hAB : ∀ a, weightAt7065 cap a < d → (A * B).coeff a = 0) :
    ∀ a, weightAt7065 cap a < d → B.coeff a = 0 := by
  classical
  suffices h : ∀ n a, weightAt7065 cap a = n → n < d → B.coeff a = 0 from fun a ha => h _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hd
    have hab := hAB a (ha.symm ▸ hd)
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single_of_mem (0, a) (by simp)] at hab
    · exact (mul_eq_zero.mp hab).resolve_left hA
    · intro b hb hbne
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
      have hb₁ : b.1 ≠ 0 := fun hz => hbne (Prod.ext hz (by simpa [hz] using hs))
      have hw := weightAt7065_add cap b.1 b.2
      rw [hs, ha] at hw
      have hpos := mixedWeight7065_pos positive hb₁
      rw [ih (weightAt7065 cap b.2) (by omega) b.2 rfl (by omega), mul_zero]

private theorem translated_const7065 (F : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) :
    (K1_13_4.translate (atPoint z y) F).coeff 0 = MvPolynomial.eval (atPoint z y) F := by
  let e : GenericRow →+* GenericX := MvPolynomial.eval (fun _ => 0)
  have he : e.comp (K1_13_4.translate (atPoint z y)) = MvPolynomial.eval (atPoint z y) := by
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp [e, K1_13_4.translate]
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero']
  exact DFunLike.congr_fun he F

private theorem mixedOrder7065_cancel {cap : ℕ} (positive : 0 < 3 * cap) (A B : GenericRow)
    (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ)
    (hA : MvPolynomial.eval (atPoint z y) A ≠ 0) (h : OrderAtHeight7065 cap (A * B) z y d) :
    OrderAtHeight7065 cap B z y d := by
  intro a ha
  by_contra! hlt
  refine (MvPolynomial.mem_support_iff.mp ha) (order7065_cancel_coeff positive
    (K1_13_4.translate (atPoint z y) A) (K1_13_4.translate (atPoint z y) B) d ?_ ?_ a hlt)
  · rwa [translated_const7065]
  · intro b hb
    rw [← map_mul]
    by_contra hne
    exact (Nat.not_lt_of_ge (h b (MvPolynomial.mem_support_iff.mpr hne))) hb

private theorem eliminate_common_7065 {cap first second : ℕ} (positive : 0 < 3 * cap)
    (Γ : Finset K) (z : K → Geom) (S : K → Polynomial Geom) (hzinj : Function.Injective z)
    {F G : GenericRow} (D : CommonPair7065 F G)
    (hOrders : ∀ γ ∈ Γ,
      OrderAtHeight7065 cap F (inclConst (z γ)) (trajectory (S γ)) first ∧
      OrderAtHeight7065 cap G (inclConst (z γ)) (trajectory (S γ)) second) :
    ∃ (book : Finset K) (Q : Lower), book ⊆ Γ ∧ book.card ≤ 59600 ∧ Q ≠ 0 ∧
      Q.totalDegree ≤ 324 ∧ lowerIndex Q ≤ 101 ∧
      ∀ γ ∈ Γ, γ ∉ book → MvPolynomial.eval (trajectory (S γ)) Q = 0 ∨
        (OrderAtHeight7065 cap D.left (inclConst (z γ)) (trajectory (S γ)) first ∧
         OrderAtHeight7065 cap D.right (inclConst (z γ)) (trajectory (S γ)) second) := by
  classical
  have fix_ne (f : GenericRow) (hf : f ∈ D.fixed) : f ≠ 0 := (D.fixed_kind f hf).1.ne_zero
  have mov_ne (f : GenericRow) (hf : f ∈ D.moving) : f ≠ 0 := (D.moving_kind f hf).1.ne_zero
  have mov_total : (∑ f ∈ D.moving, jetTotal f) ≤ 3 := by
    simpa only [jetTotal, MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne] using D.moving_total
  let combinedSeed := seedDegree (∏ f ∈ D.moving, f)
  have seed_eq : (∑ f ∈ D.moving, seedDegree f) = combinedSeed := by
    simp only [combinedSeed, seedDegree, MvPolynomial.degreeOf_prod_eq _ _ mov_ne]
  have seed_le (f : GenericRow) (hf : f ∈ D.moving) : seedDegree f ≤ combinedSeed :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans_eq seed_eq
  choose! q qn qt qi qe using (fun f hf => fixed_lower f (fix_ne f hf) (D.fixed_kind f hf).2.2)
  have exists_moving (f : GenericRow) (hf : f ∈ D.moving) :=
    moving_lower f (D.moving_kind f hf).1 (D.moving_kind f hf).2.1
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans (mov_total.trans (by decide)))
      (D.moving_kind f hf).2.2.1 (D.moving_kind f hf).2.2.2
  choose! r rn rt ri re using exists_moving
  let P : Lower := ∏ f ∈ D.fixed, q f
  let R : Lower := ∏ f ∈ D.moving, r f
  have Pn : P ≠ 0 := Finset.prod_ne_zero_iff.mpr qn
  have Rn : R ≠ 0 := Finset.prod_ne_zero_iff.mpr rn
  have Pt : P.totalDegree ≤ 260 := by
    change (∏ f ∈ D.fixed, q f).totalDegree ≤ 260
    rw [total_prod _ _ qn]
    calc _ = ∑ f ∈ D.fixed, jetTotal f := Finset.sum_congr rfl qt
      _ ≤ _ := by simpa only [jetTotal, MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne] using D.fixed_total
  have Pi : lowerIndex P ≤ 73 := by
    change lowerIndex (∏ f ∈ D.fixed, q f) ≤ 73
    rw [index_prod _ _ qn]
    calc _ = ∑ f ∈ D.fixed, jetIndex f := Finset.sum_congr rfl qi
      _ ≤ _ := by simpa only [jetIndex, MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne] using D.fixed_index
  have Rt : R.totalDegree ≤ 60 := by
    change (∏ f ∈ D.moving, r f).totalDegree ≤ 60
    rw [total_prod _ _ rn]
    calc _ ≤ ∑ f ∈ D.moving, (2 * combinedSeed) * jetTotal f :=
          Finset.sum_le_sum fun f hf => (rt f hf).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf)))
      _ = 2 * (jetTotal (∏ f ∈ D.moving, f) * combinedSeed) := by
            rw [← Finset.mul_sum]; simp only [jetTotal, MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]; ring
      _ ≤ _ := Nat.mul_le_mul_left 2 D.moving_total_seed
  have Ri : lowerIndex R ≤ 10 := by
    change lowerIndex (∏ f ∈ D.moving, r f) ≤ 10
    rw [index_prod _ _ rn]
    calc _ ≤ ∑ f ∈ D.moving, ((2 * combinedSeed) * jetIndex f + seedDegree f) := by
          apply Finset.sum_le_sum; intro f hf
          refine (ri f hf).trans ?_
          rw [Nat.add_mul, one_mul, Nat.mul_right_comm 2]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf))) _
      _ = (2 * jetIndex (∏ f ∈ D.moving, f) + 1) * combinedSeed := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, seed_eq]
          simp only [jetIndex, MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]; ring
      _ ≤ _ := D.moving_index_seed
  let book := seedBook Γ z D.pure
  have hbook : book.card ≤ 59600 := (count_seed_roots Γ z hzinj D.pure D.pure_ne).trans D.pure_degree
  refine ⟨book, P * R, fun _ h => (mem_seedBook.mp h).1, hbook, mul_ne_zero Pn Rn, ?_, ?_, ?_⟩
  · simp only [← MvPolynomial.weightedTotalDegree_one] at Pt Rt ⊢
    rw [MvPolynomial.weightedTotalDegree_mul _ _ _ Pn Rn]
    exact (Nat.add_le_add Pt Rt).trans (by decide)
  · simp only [lowerIndex_eq_weighted] at Pi Ri ⊢
    rw [MvPolynomial.weightedTotalDegree_mul _ _ _ Pn Rn]
    exact (Nat.add_le_add Pi Ri).trans (by decide)
  · intro γ hγ hnot
    let a := inclConst (z γ)
    let y := trajectory (S γ)
    change MvPolynomial.eval y (P * R) = 0 ∨ _
    by_cases hn : MvPolynomial.eval y (P * R) = 0
    · exact Or.inl hn
    rw [map_mul] at hn
    have hfixed (f : GenericRow) (hf : f ∈ D.fixed) : MvPolynomial.eval (atPoint a y) f ≠ 0 := by
      rw [qe f hf]; exact eval_prod_factor_ne_zero (left_ne_zero_of_mul hn) hf
    have hmoving (f : GenericRow) (hf : f ∈ D.moving) : MvPolynomial.eval (atPoint a y) f ≠ 0 := by
      intro h0; exact (eval_prod_factor_ne_zero (right_ne_zero_of_mul hn) hf) (re f hf _ _ h0)
    have hp : D.pure.eval a ≠ 0 := fun he => hnot (mem_seedBook.mpr ⟨hγ, he⟩)
    let A := pureSeed D.pure * (∏ f ∈ D.fixed, f ^ D.exponent f) * (∏ f ∈ D.moving, f ^ D.exponent f)
    have hA : MvPolynomial.eval (atPoint a y) A ≠ 0 := by
      simp only [A, map_mul, map_prod, map_pow, pure_eval]
      exact mul_ne_zero (mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hfixed f hf))) (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hmoving f hf))
    refine Or.inr ⟨mixedOrder7065_cancel positive A D.left a y _ hA ?_,
      mixedOrder7065_cancel positive A D.right a y _ hA ?_⟩
    · simpa only [A, ← D.left_eq] using (hOrders γ hγ).1
    · simpa only [A, ← D.right_eq] using (hOrders γ hγ).2

private def ray7065 (v : Fin 3 → GenericX) : Lower →+* Polynomial GenericX :=
  MvPolynomial.eval₂Hom C (fun i => C (v i) * Polynomial.X)

private theorem ray7065_monomial (v : Fin 3 → GenericX) (a : Fin 3 →₀ ℕ) (c : GenericX) :
    ray7065 v (MvPolynomial.monomial a c) =
      monomial a.degree (MvPolynomial.eval v (MvPolynomial.monomial a c)) := by
  rw [← C_mul_X_pow_eq_monomial]
  simp only [ray7065, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval_monomial, mul_pow, Finsupp.prod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, ← mul_assoc]
  simp only [map_mul, map_prod, map_pow]

private theorem ray7065_coeff (v : Fin 3 → GenericX) (Q : Lower) (j : ℕ) :
    (ray7065 v Q).coeff j = MvPolynomial.eval v (MvPolynomial.homogeneousComponent j Q) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [ray7065_monomial, coeff_monomial,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl)]
    by_cases h : a.degree = j <;> simp [h, Ne.symm]
  | add Q R hQ hR => rw [map_add, coeff_add, hQ, hR, map_add, map_add]

private theorem line_translation7065 (F : GenericRow) (z : GenericX) (y v : Fin 3 → GenericX) :
    ((asSeedPoly F).map ((ray7065 v).comp (K1_13_4.translate y))).comp (Polynomial.X + C (C z)) =
      (asSeedPoly (K1_13_4.translate (atPoint z y) F)).map (ray7065 v) := by
  let e := (MvPolynomial.optionEquivLeft GenericX (Fin 3)).toRingHom
  let left := (compRingHom (Polynomial.X + C (C z))).comp
    ((mapRingHom ((ray7065 v).comp (K1_13_4.translate y))).comp e)
  let right := (mapRingHom (ray7065 v)).comp (e.comp (K1_13_4.translate (atPoint z y)))
  have he : left = right := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [left, right, e, K1_13_4.translate, ray7065]
    · intro i; cases i <;> simp [left, right, e, K1_13_4.translate, ray7065, atPoint]
  exact DFunLike.congr_fun he F

private theorem line_order7065 (cap : ℕ) (F : GenericRow) (z : GenericX) (y v : Fin 3 → GenericX)
    (d : ℕ) (hF : OrderAtHeight7065 cap F z y d) :
    ∀ i j, (3 * cap) * i + 47739 * j < d →
      ((((asSeedPoly F).map ((ray7065 v).comp (K1_13_4.translate y))).taylor (C z)).coeff i).coeff j = 0 := by
  intro i j h
  change ((((asSeedPoly F).map ((ray7065 v).comp (K1_13_4.translate y))).comp
    (Polynomial.X + C (C z))).coeff i).coeff j = 0
  rw [line_translation7065, coeff_map, ray7065_coeff]
  suffices hc : MvPolynomial.homogeneousComponent j
      ((asSeedPoly (K1_13_4.translate (atPoint z y) F)).coeff i) = 0 by
    rw [hc, map_zero]
  apply MvPolynomial.homogeneousComponent_eq_zero'
  intro a ha hj
  have hmem : a.optionElim i ∈ (K1_13_4.translate (atPoint z y) F).support := by
    rw [← MvPolynomial.mem_support_coeff_optionEquivLeft]; exact ha
  have hb := hF _ hmem
  have hweight : weightAt7065 cap (a.optionElim i) = (3 * cap) * i + 47739 * j := by
    change (3 * cap) * a.optionElim i none + 47739 * (a.optionElim i).some.degree = _
    rw [Finsupp.optionElim_apply_none, Finsupp.some_optionElim, hj]
  rw [hweight] at hb
  exact (Nat.not_lt_of_ge hb) h

private theorem order_of_rays7065 (Q : Lower) (y : Fin 3 → GenericX) (d : ℕ)
    (h : ∀ v, Polynomial.X ^ d ∣ ray7065 v (K1_13_4.translate y Q)) :
    LowerOrder Q y d := by
  let _ : Infinite GenericX := Infinite.of_injective inclConst inclConst.injective
  intro a ha
  change d ≤ a.degree
  by_contra! ha'
  have hm : MvPolynomial.homogeneousComponent a.degree (K1_13_4.translate y Q) = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero, ← ray7065_coeff]
    exact (X_pow_dvd_iff (n := d) (f := ray7065 v (K1_13_4.translate y Q))).mp (h v) a.degree ha'
  have hc := congrArg (fun P : Lower => P.coeff a) hm
  simp [MvPolynomial.coeff_homogeneousComponent] at hc
  exact (MvPolynomial.mem_support_iff.mp ha) hc

private theorem order7065_pad {cap d : ℕ} {F : GenericRow} {z : GenericX} {y : Fin 3 → GenericX}
    (a : Polynomial Geom) (h : OrderAtHeight7065 cap F z y d) :
    OrderAtHeight7065 cap (pad F a) z y d := by
  classical
  intro m hm
  rw [pad, map_mul] at hm
  obtain ⟨u, hu, v, _, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  exact (h u hu).trans (by rw [weightAt7065_add]; exact Nat.le_add_right _ _)

theorem contact7065 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hw : ∀ γ ∈ Γ, ∃ T : Finset I, 178808 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (node i) = w i)
    (P : PoleData Γ s) (hh : P.H.natDegree ≤ 200) :
    Koala6979.Finish14.Contact Γ s 12800 := by
  obtain ⟨L⟩ := K1_13_4_1.proof Γ s P
  obtain ⟨f, ind, memb⟩ := firstLayer7065 w P L hh
  let i0 : Fin 1 := 0
  have src := memb i0
  obtain ⟨G, hG, ⟨D⟩⟩ := select7065 w Γ s P L (f i0) (ind.ne_zero i0) ⟨src.1.1, src.2⟩
    (secondLayer7065 w P L hh)
  have hOrders : ∀ γ ∈ Γ,
      OrderAtHeight7065 200 (K1_13_4.toGeneric (f i0)) (inclConst (P.z γ)) (trajectory (extend (s γ))) 894228 ∧
      OrderAtHeight7065 200 (K1_13_4.toGeneric G) (inclConst (P.z γ)) (trajectory (extend (s γ))) 411529 :=
    fun γ hγ =>
      ⟨source_order_7065 hw P L src.1 hγ hh (by decide),
       filtered_order_7065 hw P L hh (by decide) G hG hγ⟩
  obtain ⟨book, Q, hsub, hcard, hQ, htQ, hiQ, hcover⟩ :=
    eliminate_common_7065 (by decide : 0 < 3 * 200) Γ P.z (fun γ => extend (s γ)) P.injective D hOrders
  obtain ⟨J⟩ := padded27 D.left_ne D.right_ne D.proper D.left_caps D.right_caps
  let R := seedResultant27 (pad D.left J.a) (pad D.right J.b)
  refine ⟨book, Q, D.left, D.right, J, hsub, hcard, hQ, htQ, ?_, D.proper, ?_⟩
  · rwa [← lowerIndex_eq_weighted]
  intro γ hγ hb
  rcases hcover γ hγ hb with he | ho
  · exact Or.inl he
  · refine Or.inr ?_
    change LowerOrder R (trajectory (extend (s γ))) 12800
    apply order_of_rays7065
    intro v
    have hline :
        resultant ((asSeedPoly (pad D.left J.a)).map ((ray7065 v).comp (K1_13_4.translate (trajectory (extend (s γ))))))
          ((asSeedPoly (pad D.right J.b)).map ((ray7065 v).comp (K1_13_4.translate (trajectory (extend (s γ))))))
          11800 19100 =
        ray7065 v (K1_13_4.translate (trajectory (extend (s γ))) R) := by
      unfold R seedResultant27
      rw [resultant_map_map, RingHom.comp_apply]
    rw [← hline, ← resultant_taylor_formal _ _ (C (inclConst (P.z γ)))
      (natDegree_map_le.trans J.degree_left.le) (natDegree_map_le.trans J.degree_right.le)]
    exact resultant_order_7065 (R := GenericX) _ _
      (line_order7065 200 (pad D.left J.a) (inclConst (P.z γ)) (trajectory (extend (s γ))) v _
        (order7065_pad J.a ho.1))
      (line_order7065 200 (pad D.right J.b) (inclConst (P.z γ)) (trajectory (extend (s γ))) v _
        (order7065_pad J.b ho.2))

end
end HeightFactors7065

section Window7065
noncomputable section
open Polynomial Finset
open P1 (Words K I node)
open K1_13 (Geom embed extend PoleData)
open Koala6979
open Koala6979.Proof04 (idx)
open Koala6979.Finish14 (Contact lower_order_mem)
open scoped Classical Polynomial

variable {u : Words} {del : Finset I} {Γ : Finset K}
variable {C₀ N : ℕ} (M : P1.ModelAt C₀ u del) (F : P1.FamilyAt N M Γ)

theorem scalar_degree_7065 (γ : K) (hγ : γ ∈ Γ) :
    (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat := by
  rcases (F.mark γ hγ).scalar_degree with hz | hd
  · simp [hz]
  · change ((F.scalar γ).natDegree : ℤ) ≤ 131071 + M.overhead at hd
    omega

theorem pole_of_family_7065 (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 200) :
    ∃ P : PoleData Γ F.scalar, P.H.natDegree = M.overhead.toNat := by
  have room : M.overhead.toNat ≤ (extend M.E).natDegree := by
    rw [extend, natDegree_map]; unfold P1.ModelAt.overhead; omega
  obtain ⟨H, mon, deg, div⟩ := K1_13.trim_divisor _ (M.E_monic.map embed) _ room
  have unit {B : Polynomial K} (h : IsCoprime B M.E) : IsCoprime (extend B) H :=
    (h.map (Polynomial.mapRingHom embed)).of_isCoprime_of_dvd_right div
  have amp (γ : K) :
      extend (M.amplitude γ) = extend M.A₀ + C (embed (M.label γ)) * extend M.A₁ := by
    simp only [P1.ModelAt.amplitude, extend, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  have regular (i : I) : H.eval (embed (node i)) ≠ 0 := by
    intro hz
    have hn : (extend M.E).eval (embed (node i)) ≠ 0 := by
      rw [extend, Polynomial.eval_map_apply]
      exact (map_ne_zero embed).mpr (M.E_nodes i)
    obtain ⟨U, hu⟩ := div
    apply hn
    change (M.E.map embed).eval (embed (node i)) = 0
    rw [hu, eval_mul, hz, zero_mul]
  have inj : Function.Injective (fun γ => embed (M.label γ)) := fun a b hab =>
    sub_left_inj.mp (embed.injective hab)
  refine ⟨⟨H, mon, ⟨by omega, by omega⟩, regular, ?_, fun γ => embed (M.label γ), inj,
    extend M.factor, extend M.Q, extend M.A₀, extend M.A₁,
    unit M.coprime_factor.symm, unit M.offset_reduced, unit M.first_amplitude_unit,
    ?_, ?_⟩, deg⟩
  · intro γ hγ; rw [deg]; exact scalar_degree_7065 M F γ hγ
  · intro γ hγ; rw [← amp]; exact unit (F.mark γ hγ).pole_unit
  · intro γ hγ
    rw [← amp]
    have hd : M.E ∣ M.factor * M.amplitude γ * F.scalar γ + C (M.label γ) * M.Q := by
      refine ⟨M.decoder (F.mark γ hγ).bad, ?_⟩
      rw [← (F.mark γ hγ).identity, sub_add_cancel]
    simpa only [extend, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
      using div.trans (Polynomial.map_dvd embed hd)

theorem family_contact_7065 (ha : 178808 ≤ N) (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 200) :
    Contact Γ F.scalar 12800 := by
  obtain ⟨P, hdeg⟩ := pole_of_family_7065 M F lo hi
  exact contact7065 (w := M.word) (fun γ h =>
    ⟨(F.mark γ h).bad.support, ha.trans (F.mark γ h).bad.agreement, (F.mark γ h).scalar_hits⟩) P (by omega)

theorem to_pair_7065 {s : K → K[X]} {r : ℕ} (high : 12800 ≤ r)
    (data : Contact Γ s r) :
    ∃ E ⊆ Γ, E.card ≤ 59600 ∧ Nonempty (Solve14.Pair Γ E s) := by
  obtain ⟨E, H, F, G, J, sub, hc, hn, ht, hi, _, orders⟩ := data
  let R := Low6969Fat.seedResultant27 (K1_13_4.pad F J.a) (K1_13_4.pad G J.b)
  have hj : idx R ≤ 71070000 := (K1_13_4_5.lowerIndex_eq_weighted R).symm.le.trans J.index
  refine ⟨E, sub, hc, ⟨⟨R, H, J.nonzero, hn, J.total, hj, ht.trans (by decide), hi, ?_⟩⟩⟩
  intro a ha hH
  generalize (12800 : ℕ) = n at high ⊢
  rw [Solve14.mark3_eq] at hH ⊢
  obtain ⟨hg, hne⟩ := mem_sdiff.mp ha
  refine Ideal.pow_le_pow_right high ?_
  exact lower_order_mem ((orders a hg hne).resolve_left (fun hz => hH (RingHom.mem_ker.mpr hz)))

theorem price_contact_7065 {s : K → K[X]} {w : I → K} {r : ℕ} (high : 12800 ≤ r)
    (hm : Part19.Messages6979 w Γ s) (data : Contact Γ s r) :
    Γ.card ≤ 261855586787903766 := by
  obtain ⟨E, _, size, ⟨A⟩⟩ := to_pair_7065 high data
  obtain ⟨H, full⟩ := Join03.full_head w
  have price := Merge03.price_pair hm A size H full
  have used : (Γ ∩ E).card ≤ 59600 := (Finset.card_le_card Finset.inter_subset_right).trans size
  omega

include F in
theorem priced_7065 (ha : 178808 ≤ N) (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 200) :
    Γ.card ≤ 261855586787903766 := by
  have hm : Part19.Messages6979 M.word Γ F.scalar := by
    refine ⟨F.distinct, ?_, ?_⟩
    · intro γ hγ
      have := scalar_degree_7065 M F γ hγ
      omega
    · intro γ hγ
      exact ⟨(F.mark γ hγ).bad.support, ha.trans (F.mark γ hγ).bad.agreement,
        (F.mark γ hγ).scalar_hits⟩
  exact price_contact_7065 (le_refl 12800) hm (family_contact_7065 M F ha lo hi)

/-- Certified Range 1 window bound at 70.65 (`A = 178,808`, `1 <= h <= 200`,
`PRICE_CONTACT = 261,855,586,787,903,766`, zero surcharge). -/
theorem low_window_7065 : Part01.WindowBound 1 200 261855586787903766 :=
  fun _ _ M _ F lo hi => priced_7065 M F (by decide) lo hi

end
end Window7065

end Koala7065.Height1640Scale
