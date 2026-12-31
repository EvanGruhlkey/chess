import Game

def rows := parse (include_str "strategy.hex")
def idx := index rows
def white := policy rows idx
def depth := (findRow rows idx start).d

theorem allRows : rows.all (valid rows idx) = true := by native_decide
theorem rootPresent : link rows idx start (depth+1) 0 true = true := by native_decide
theorem initialClock : 0 + 2*(findRow rows idx start).q ≤ 97 := by native_decide

theorem mallett : Wins white code depth 0 start :=
  sound allRows depth 0 start rootPresent initialClock

theorem firstMove : white start = 213 := by native_decide
#print axioms mallett
#eval depth
#eval rows.size
