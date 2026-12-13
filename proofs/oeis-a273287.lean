import OMAStatements.S_oeis_a273287

/-!
The original disproof (#64601) of Sun's conjecture uses residue 1044 modulo 1296.
We find the sharp box for that obstruction: the least possible maximum coordinate
is 1625. Every other residue already occurs with all coordinates at most 1225.
A bit records each witnessed residue; only bounded divisors of a cube need be paired.
-/

namespace CubeBox273287

def form (x y z : ℕ) := x^3 + 2*y^3 + 3*z^3

private theorem nonzero_factors (x y z : ℕ) (h : form x y z % 1296 = 1044) :
    x*y*z % 3 ≠ 0 := by
  have table : ∀ a b c : Fin 27, form a b c % 27 = 18 → (a.val*b.val*c.val) % 3 ≠ 0 := by
    decide +kernel
  have m := Nat.ModEq.of_dvd (by decide : 27 ∣ 1296)
    (show form x y z ≡ 1044 [MOD 1296] from h)
  have a := Nat.mod_modEq x 27
  have b := Nat.mod_modEq y 27
  have c := Nat.mod_modEq z 27
  have e := (((a.pow 3).add ((b.pow 3).mul_left 2)).add ((c.pow 3).mul_left 3)).trans m
  exact ((a.mul b).mul c |>.of_dvd (by decide : 3 ∣ 27)) ▸
    table (Fin.ofNat 27 x) (Fin.ofNat 27 y) (Fin.ofNat 27 z) e

private def factors (v : ℕ) := (List.range 1625).filter (fun x => v % x == 0)

private def safe (t : ℕ) : Bool :=
  let v := t^3
  let ds := factors v
  t % 3 == 0 || ds.all fun x => ds.all fun y =>
    let z := v / (x*y)
    decide (x*y*z = v → z < 1625 → form x y z % 1296 ≠ 1044)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blocks (j : ℕ) (hj : j < 51) : (List.range' (32*j) 32).all safe = true := by
  interval_cases j <;> decide +kernel

theorem lower {x y z t : ℕ} (cube : x*y*z = t^3) (res : form x y z % 1296 = 1044) :
    1625 ≤ max x (max y z) := by
  by_contra! small
  simp only [max_lt_iff] at small
  obtain ⟨hx, hy, hz⟩ := small
  have prod := nonzero_factors x y z res
  have root : t % 3 ≠ 0 := by
    intro h
    exact prod (by rw [cube, Nat.pow_mod, h])
  have ht : t < 1625 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [← cube]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hx hy) hz
  have xm : x ∈ factors (t^3) := by simp [factors, ← cube, hx, Nat.mul_assoc]
  have ym : y ∈ factors (t^3) := by simp [factors, ← cube, hy, Nat.mul_right_comm x y z]
  have h := List.all_eq_true.mp (blocks (t/32) (by omega)) t (List.mem_range'_1.mpr (by omega))
  simp only [safe, Bool.or_eq_true, beq_iff_eq] at h
  have cert := List.all_eq_true.mp (List.all_eq_true.mp (h.resolve_left root) x xm) y ym
  have pos : 0 < x*y := by by_contra! h; simp [show x*y=0 by omega] at prod
  rw [← cube, Nat.mul_div_cancel_left _ pos] at cert
  exact of_decide_eq_true cert rfl hz res

private abbrev Witness := ℕ × ℕ × ℕ × ℕ

private def candidates : List Witness :=
  [(35,0,35,0),(97,0,97,0),(1625,8,169,130)] ++
  [210,140,280,105,60,70,273,110,35,175,154,350,330,55,75,322,899,
   133,77,50,651,483,231,11,393,115,575,39,148,130].flatMap fun t =>
    let ds := factors (t^3)
    ds.flatMap fun x => ds.map fun y => (x,y,t^3/(x*y),t)

private abbrev Fits (r x y z t : ℕ) :=
  x*y*z = t^3 ∧ max x (max y z) ≤ (if r=1044 then 1625 else 1225)

private def mark (w : Witness) :=
  let (x,y,z,t) := w
  let r := form x y z % 1296
  if Fits r x y z t then 2^r else 0

private theorem extract (ws : List Witness) (r : ℕ)
    (h : (ws.foldr (fun w m => mark w ||| m) 0).testBit r) :
    ∃ x y z t, form x y z % 1296 = r ∧ Fits r x y z t := by
  induction ws with
  | nil => simp at h
  | cons w ws ih =>
    obtain ⟨x,y,z,t⟩ := w
    simp only [List.foldr, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨x,y,z,t,?_⟩
      simp only [mark] at h
      split at h <;> simp_all [Nat.testBit_two_pow]
      assumption
    · exact ih h

/-- Every other residue has a witness with maximum coordinate at most 1225. -/
theorem coverage (r : ℕ) (hr : r < 1296) :
    ∃ x y z t, form x y z % 1296 = r ∧ Fits r x y z t := by
  apply extract candidates
  have table : candidates.foldr (fun w m => mark w ||| m) 0 = 2^1296-1 := by
    set_option maxRecDepth 1000000 in decide +kernel
  rwa [table, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

end CubeBox273287

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a273287.main) := by
  intro h
  obtain ⟨x,y,z,hx,hy,hz,⟨t,ht⟩,hr⟩ := h 1296 (by decide) 1044 (by decide)
  have := CubeBox273287.lower ht hr
  omega
