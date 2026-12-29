import Data
open FB
def moveText (m : Move) : String := String.mk [Char.ofNat (97+m.1%5), Char.ofNat (49+m.1/5),Char.ofNat (97+m.2.1%5), Char.ofNat (49+m.2.1/5)]
def parseMove (x : String) : Move :=
  let n := fun i => x.toList[i]!.toNat
  (n 0 - 97 + 5*(n 1-49), n 2 - 97 + 5*(n 3-49), 0)
def legalLine (h : String) : Bool :=
  ((h.splitOn " ").foldl (fun (s,ok) x =>
    let m := parseMove x
    (play s m, ok && (moves s).contains m)) (start,true)).2
#eval (moves start).map moveText
#eval (moves (parse "b2b3")).map moveText
#eval (pseudo start)[3]! |> moveText
#eval (pseudo (parse "e2e3"))[4]! |> moveText
#eval legalLine "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3 b3c2 d1c2 b5b3 c2d1 b3d1 a1d1 e3c5 c3e2 c5e3 e2c3 e3c5"
#eval parse "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3 b3c2 d1c2 b5b3 c2d1 b3d1 a1d1 e3c5" == parse "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3 b3c2 d1c2 b5b3 c2d1 b3d1 a1d1 e3c5 c3e2 c5e3 e2c3 e3c5"

def boardInfo (h : String) : List Nat × Bool × Bool :=
  let s := parse h
  ((sq.map (get s)), s.black, checked s s.black)
#eval boardInfo ""
#eval boardInfo "a2a3"
#eval legalLine "a2a3"
#eval boardInfo "b1a3"
#eval legalLine "b1a3"
#eval boardInfo "b1c3"
#eval legalLine "b1c3"
#eval boardInfo "b2b3"
#eval legalLine "b2b3"
#eval boardInfo "c2c3"
#eval legalLine "c2c3"
#eval boardInfo "d2d3"
#eval legalLine "d2d3"
#eval boardInfo "e2e3"
#eval legalLine "e2e3"
#eval boardInfo "e2e3 d4e3"
#eval legalLine "e2e3 d4e3"
#eval boardInfo "e2e3 d4e3 a2a3"
#eval legalLine "e2e3 d4e3 a2a3"
#eval boardInfo "e2e3 d4e3 a2a3 e3e2"
#eval legalLine "e2e3 d4e3 a2a3 e3e2"
#eval boardInfo "e2e3 d4e3 a2a3 e3e2 d1e2"
#eval legalLine "e2e3 d4e3 a2a3 e3e2 d1e2"
#eval boardInfo "e2e3 d4e3 a2a3 e3e2 d1e2 e4e3"
#eval legalLine "e2e3 d4e3 a2a3 e3e2 d1e2 e4e3"
#eval boardInfo "e2e3 d4e3 d2e3"
#eval legalLine "e2e3 d4e3 d2e3"
#eval boardInfo "e2e3 d4e3 d2e3 d5e3"
#eval legalLine "e2e3 d4e3 d2e3 d5e3"
#eval boardInfo "e2e3 d4e3 d2e3 d5e3 c1e3"
#eval legalLine "e2e3 d4e3 d2e3 d5e3 c1e3"
#eval boardInfo "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3"
#eval legalLine "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3"
#eval boardInfo "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3"
#eval legalLine "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3"
#eval boardInfo "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3"
#eval legalLine "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3"
#eval boardInfo "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3"
#eval legalLine "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3"
#eval boardInfo "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3 b3c2 d1c2 b5b3 c2d1 b3d1 a1d1 e3c5"
#eval legalLine "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3 b3c2 d1c2 b5b3 c2d1 b3d1 a1d1 e3c5"
#eval boardInfo "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3 b3c2 d1c2 b5b3 c2d1 b3d1 a1d1 e3c5 c3e2"
#eval legalLine "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3 b3c2 d1c2 b5b3 c2d1 b3d1 a1d1 e3c5 c3e2"
#eval boardInfo "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3 b3c2 d1c2 b5b3 c2d1 b3d1 a1d1 e3c5 c3e2 c5e3"
#eval legalLine "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3 b3c2 d1c2 b5b3 c2d1 b3d1 a1d1 e3c5 c3e2 c5e3"
#eval boardInfo "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3 b3c2 d1c2 b5b3 c2d1 b3d1 a1d1 e3c5 c3e2 c5e3 e2c3"
#eval legalLine "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3 b3c2 d1c2 b5b3 c2d1 b3d1 a1d1 e3c5 c3e2 c5e3 e2c3"
#eval boardInfo "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3 b3c2 d1c2 b5b3 c2d1 b3d1 a1d1 e3c5 c3e2 c5e3 e2c3 e3c5"
#eval legalLine "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3 b3c2 d1c2 b5b3 c2d1 b3d1 a1d1 e3c5 c3e2 c5e3 e2c3 e3c5"
