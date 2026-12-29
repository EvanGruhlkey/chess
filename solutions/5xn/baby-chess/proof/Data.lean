import Check
namespace FB
def parse (h : String) : State :=
  (h.splitOn " " |>.filter (· != "")).foldl (fun s x =>
    let n := fun i => x.toList[i]!.toNat
    let i := n 0 - 97 + 5*(n 1-49)
    let j := n 2 - 97 + 5*(n 3-49)
    let r := if x.length == 5 then (" PNBRQK".toList.idxOf x.toList[4]!) else 0
    play s (i,j,r)) start
def safe (a : Bool) (ss : List State) := ∀ s ∈ ss, ∀ n, ¬ Win a n s
end FB
