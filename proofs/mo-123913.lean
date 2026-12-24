import OMAStatements.S_mo_123913

open OMA.S_mo_123913

private theorem sumChi (x y : Space) : chi (.sum x y) = chi x + chi y := by
  simp [chi, cells]
  ring

private theorem prodChi (x y : Space) : chi (.prod x y) = chi x * chi y := by
  simp [chi, cells]
  ring

private theorem scalarChi (d : ℤ) : chi (scalar d) = d := by
  cases d <;> simp [chi, scalar, cells] <;> omega

private theorem locusChi (ds : List ℤ) (i : ℕ) : chi (locus ds i) = elem ds i := by
  induction ds generalizing i with
  | nil => cases i <;> simp [locus, chi, cells, elem]
  | cons d ds ih =>
    cases i with
    | zero => simp [locus, chi, cells, elem]
    | succ i => rw [locus, elem, sumChi, prodChi, scalarChi, ih, ih]

private theorem unionChi (f : ℕ → Space) (n : ℕ) :
    chi (unionN f n) = ∑ i ∈ Finset.range n, chi (f i) := by
  induction n with
  | zero => simp [unionN, chi, cells]
  | succ n ih => rw [unionN, sumChi, ih, Finset.sum_range_succ]

theorem OMA.solution : type_of% @OMA.S_mo_123913.main := by
  intro ds P
  induction P with
  | const a =>
    intro n
    by_cases h : n = 0
    · simp [build, coeff, h, scalarChi]
    · simp [build, coeff, h, chi, cells]
  | chern i =>
    intro n
    by_cases h : i = n
    · simp [build, coeff, h, locusChi]
    · simp [build, coeff, h, chi, cells]
  | plus x y ih jh => intro n; rw [build, coeff, sumChi, ih, jh]
  | times x y ih jh => intro n; simp only [build, coeff, unionChi, prodChi, ih, jh]
