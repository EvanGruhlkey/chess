import Sound
import Part0
import Part1
import Part2
import Part3
import Part4
import Part5
namespace Court
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
theorem closed : verify root root = true := (combine 509243 (combine 199504 (combine 139085 (combine 96271 (combine 69392 (combine 39849 (combine 29187 ok0 ok1) (combine 59649 ok2 ok3)) (combine 89391 (combine 79823 ok4 ok5) (combine 92693 ok6 ok7))) (combine 109387 (combine 99891 (combine 99345 ok8 ok9) (combine 107324 ok10 ok11)) (combine 129380 (combine 125740 ok12 ok13) (combine 134267 ok14 ok15)))) (combine 179260 (combine 160745 (combine 152043 (combine 147302 ok16 ok17) (combine 158064 ok18 ok19)) (combine 169245 (combine 165097 ok20 ok21) (combine 172046 ok22 ok23))) (combine 192364 (combine 189043 (combine 184053 ok24 ok25) (combine 189764 ok26 ok27)) (combine 196247 (combine 194092 ok28 ok29) (combine 197345 ok30 (combine 199062 ok31 ok32)))))) (combine 349180 (combine 298091 (combine 269018 (combine 219849 (combine 206591 ok33 ok34) (combine 247560 ok35 ok36)) (combine 289615 (combine 279085 ok37 ok38) (combine 294095 ok39 ok40))) (combine 314675 (combine 301695 (combine 299563 ok41 ok42) (combine 309194 ok43 ok44)) (combine 325097 (combine 319604 ok45 ok46) (combine 328147 ok47 (combine 329589 ok48 ok49))))) (combine 389567 (combine 371645 (combine 361784 (combine 357046 ok50 ok51) (combine 369025 ok52 ok53)) (combine 381546 (combine 379081 ok54 ok55) (combine 385721 ok56 ok57))) (combine 397049 (combine 392697 (combine 390784 ok58 ok59) (combine 395680 ok60 ok61)) (combine 399581 (combine 399024 ok62 ok63) (combine 501398 ok64 (combine 506281 ok65 ok66))))))) (combine 694298 (combine 593168 (combine 562348 (combine 529183 (combine 518247 (combine 509847 ok67 ok68) (combine 521307 ok69 ok70)) (combine 541368 (combine 534802 ok71 ok72) (combine 549398 ok73 ok74))) (combine 579894 (combine 569823 (combine 568342 ok75 ok76) (combine 576294 ok77 ok78)) (combine 589741 (combine 586231 ok79 ok80) (combine 591348 ok81 ok82)))) (combine 623841 (combine 599710 (combine 597283 (combine 594862 ok83 ok84) (combine 599207 ok85 ok86)) (combine 609398 (combine 603257 ok87 ok88) (combine 619054 ok89 ok90))) (combine 659203 (combine 640791 (combine 629749 ok91 ok92) (combine 650214 ok93 ok94)) (combine 689207 (combine 679293 ok95 ok96) (combine 690745 ok97 (combine 693217 ok98 ok99)))))) (combine 789543 (combine 729146 (combine 704835 (combine 699237 (combine 698014 ok100 ok101) (combine 699780 ok102 ok103)) (combine 716849 (combine 709526 ok104 ok105) (combine 721853 ok106 ok107))) (combine 752684 (combine 739694 (combine 732604 ok108 ok109) (combine 749168 ok110 ok111)) (combine 763148 (combine 759804 ok112 ok113) (combine 769384 ok114 (combine 783524 ok115 ok116))))) (combine 814096 (combine 796840 (combine 792641 (combine 790894 ok117 ok118) (combine 794806 ok119 ok120)) (combine 799648 (combine 799164 ok121 ok122) (combine 806524 ok123 ok124))) (combine 869097 (combine 839095 (combine 827065 ok125 ok126) (combine 856207 ok127 ok128)) (combine 895097 (combine 891596 ok129 ok130) (combine 899025 ok131 (combine 899605 ok132 ok133))))))))
theorem knightCourt : Draw start :=
  solve (h := root) (m := 23) closed (by decide +kernel) (by decide +kernel)
#print axioms knightCourt

theorem openings : moves start = [678032,678052,678015,679018] := by decide +kernel
theorem rc2 : step start 23 = some 678015 ∧ Draw 678015 := by
  constructor
  · decide +kernel
  · exact solve (h := root) (m := 23) closed (by decide +kernel) (by decide +kernel)
#print axioms rc2
theorem blackReplies :
    reply root 678032 20 = true ∧ reply root 678052 23 = true ∧
    reply root 678015 23 = true ∧ reply root 679018 21 = true := by decide +kernel
#print axioms blackReplies
def follows : List Nat → Bool
  | [] | [_] => true
  | a::b::xs => (moves a).contains b && follows (b::xs)
theorem illustrated : follows [12678, 678015, 19675, 675018, 18673, 693718, 718643, 643715, 715640, 640712, 792641, 641782, 789621, 621784, 789641, 641780, 789601, 601784, 789641] = true := by decide +kernel
theorem illustratedReplies : reply root 12678 23 = true ∧
  reply root 678015 23 = true ∧
  reply root 19675 26 = true ∧
  reply root 675018 21 = true ∧
  reply root 18673 7 = true ∧
  reply root 693718 13 = true ∧
  reply root 718643 23 = true ∧
  reply root 643715 18 = true ∧
  reply root 715640 20 = true ∧
  reply root 640712 19 = true ∧
  reply root 792641 17 = true ∧
  reply root 641782 11 = true ∧
  reply root 789621 22 = true ∧
  reply root 621784 13 = true ∧
  reply root 789641 18 = true ∧
  reply root 641780 9 = true ∧
  reply root 789601 22 = true ∧
  reply root 601784 13 = true := by decide +kernel
