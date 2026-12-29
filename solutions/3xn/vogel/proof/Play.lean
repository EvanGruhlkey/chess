import Result
open Vogel

def square (i : Nat) : String :=
  String.singleton (Char.ofNat (100 + i%3)) ++ toString (i/3+1)

def coord (s t : Board) : String :=
  let a := us s
  let z := them t
  if a.king != z.king then square a.king ++ square z.king
  else
    let i := (a.men.find? (fun x => !z.men.contains x)).getD 0
    let j := (z.men.find? (fun x => !a.men.contains x)).getD 0
    let suffix := if i < 24 && j >= 24 then ["","n","b","r","q"][j/24]! else ""
    square (i%24) ++ square (j%24) ++ suffix

def main (args : List String) : IO Unit := do
  let mut b := start
  for arg in args do
    match (moves b).find? (fun c => coord b c == arg) with
    | none => throw (IO.userError s!"Illegal move {arg}. Legal moves: {(moves b).map (coord b)}")
    | some c => b := c
  let side := if b.turn then "Black" else "White"
  let a := if b.turn then blackTable else whiteTable
  if (moves b).isEmpty then
    IO.println (if check b then "Checkmate" else "Stalemate")
  else if inside a b then
    IO.println s!"{side} can avoid losing with: {(options a b).map (coord b)}"
  else
    IO.println s!"Outside the {side} certificate. No conclusion."
