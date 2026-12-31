import G29Log
example (x : ℝ) (hx : 0 ≤ x) (h : x < 1) : -x - Real.log (1-x) ≤ x^2 :=
  (P30.G29.factor hx h).2.2
