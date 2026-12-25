import OMAStatements.S_mo_336973

/-!
Put v = t³/b. The two cubics have the common factor 125v² + 304v - 64
after clearing denominators. Their negative ratio is a square. To recover
v, eliminate the quadratic term from the equations given by x₁/x₂ and y.
Then x₂ recovers t. The construction does not require extracting roots of b.
-/

open Polynomial

private theorem param {K F : Type} [Field K] [Field F] [Algebra K F]
    (t b v : F) (ht : t ≠ 0) (htv : t ^ 3 = b * v)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hv : v ≠ 0) (hp : v + 1 ≠ 0) (hm : v - 8 ≠ 0)
    (hl : 5 * v - 4 ≠ 0) (hq : 5 * v ^ 2 + 280 * v + 32 ≠ 0) :
    ∃ x z y : F, (x ^ 3 + b) * y ^ 2 + z ^ 3 + b = 0 ∧
      t ∈ IntermediateField.adjoin K ({x,z,y} : Set F) := by
  have h16 : (16 : F) ≠ 0 := by convert pow_ne_zero 4 h2 using 1; ring
  have h9 : (9 : F) ≠ 0 := by convert pow_ne_zero 2 h3 using 1; ring
  have h27 : (27 : F) ≠ 0 := by convert pow_ne_zero 3 h3 using 1; ring
  have h576 : (576 : F) ≠ 0 := by convert mul_ne_zero (pow_ne_zero 6 h2) h9 using 1; ring
  let x := -t * (5*v+32) / (16*(v+1))
  let z := t * (5*v-4) / (9*v)
  let y := 64*(v+1)^2 / (27*v*(v-8))
  refine ⟨x,z,y,?_,?_⟩
  · dsimp [x,z,y]
    field_simp
    ring_nf
    simp only [htv]
    ring
  let A := 80*x+45*z
  let B := 16*x+288*z
  let C := -64*x
  let L := 27*y-64
  let M := -216*y-128
  have e : A*v^2+B*v+C = 0 := by
    dsimp [A,B,C,x,z]
    field_simp
    ring
  have f : L*v^2+M*v-64 = 0 := by
    dsimp [L,M,y]
    field_simp
    ring
  have hd : B*L-A*M ≠ 0 := by
    have eq : B*L-A*M = -576*t*(5*v^2+280*v+32)/(v^2*(v-8)*(v+1)) := by
      dsimp [A,B,L,M,x,z,y]
      field_simp
      ring
    rw [eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h576) ht) hq)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hv) hm) hp)
  let S := IntermediateField.adjoin K ({x,z,y} : Set F)
  have hx : x ∈ S := IntermediateField.subset_adjoin K _ (by simp)
  have hz : z ∈ S := IntermediateField.subset_adjoin K _ (by simp)
  have hy : y ∈ S := IntermediateField.subset_adjoin K _ (by simp)
  have hn (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : F) ∈ S := S.natCast_mem n
  have hvS : v ∈ S := by
    have eq : v = (-64*A-C*L)/(B*L-A*M) := by
      apply (eq_div_iff hd).2
      linear_combination L * e - A * f
    rw [eq]
    unfold A B C L M
    repeat first | assumption | apply S.div_mem | apply S.mul_mem | apply S.sub_mem |
      apply S.add_mem | apply S.neg_mem | exact hn _
  have eq : t = z*(9*v)/(5*v-4) := by
    dsimp [z]
    field_simp
  change t ∈ S
  rw [eq]
  repeat first | assumption | apply S.div_mem | apply S.mul_mem | apply S.sub_mem | exact hn _

private theorem nonvanish {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : F) (htr : Transcendental K v) (h2 : (2 : K) ≠ 0) :
    v + 1 ≠ 0 ∧ v - 8 ≠ 0 ∧ 5*v - 4 ≠ 0 ∧ 5*v^2 + 280*v + 32 ≠ 0 := by
  have h4 : (4 : K) ≠ 0 := by convert pow_ne_zero 2 h2 using 1; ring
  have h8 : (8 : K) ≠ 0 := by convert pow_ne_zero 3 h2 using 1; ring
  have h32 : (32 : K) ≠ 0 := by convert pow_ne_zero 5 h2 using 1; ring
  have aux (P : K[X]) (h : P.eval 0 ≠ 0) : aeval v P ≠ 0 :=
    fun hz => htr ⟨P, fun eq => h (by rw [eq]; simp), hz⟩
  have hp := aux (X+1) (by simp)
  have hm := aux (X-8) (by simp [h8])
  have hl := aux (5*X-4) (by simp [h4])
  have hq := aux (5*X^2+280*X+32) (by simp [h32])
  rw [map_add, aeval_X, map_one] at hp
  rw [map_sub, aeval_X, map_ofNat] at hm
  rw [map_sub, map_mul, aeval_X, map_ofNat, map_ofNat] at hl
  rw [map_add, map_add, map_mul, map_mul, map_pow, aeval_X,
    map_ofNat, map_ofNat, map_ofNat] at hq
  exact ⟨hp,hm,hl,hq⟩

theorem OMA.solution : type_of% @OMA.S_mo_336973.main := by
  intro p hprime hp3 hp4 b hb _
  let t : (RatFunc (ZMod p)) := RatFunc.X
  let B : (RatFunc (ZMod p)) := algebraMap (ZMod p) (RatFunc (ZMod p)) b
  let v := t^3 / B
  have hB : B ≠ 0 := (_root_.map_ne_zero (algebraMap (ZMod p) (RatFunc (ZMod p)))).mpr hb
  have ht : t ≠ 0 := RatFunc.X_ne_zero
  have he : t^3 = B*v := (mul_div_cancel₀ _ hB).symm
  have htr : Transcendental (ZMod p) v := by
    intro h
    have hpow : Transcendental (ZMod p) (t^3) := RatFunc.transcendental_X.pow (by decide)
    rw [he] at hpow
    exact hpow ((isAlgebraic_algebraMap b).mul h)
  have hn (n : ℕ) (h : 0 < n) (hnp : n < p) : (n : (ZMod p)) ≠ 0 := by
    exact fun hz => (Nat.not_dvd_of_pos_of_lt h hnp) ((CharP.cast_eq_zero_iff (ZMod p) p n).mp hz)
  have h2 : (2 : (ZMod p)) ≠ 0 := by simpa using hn 2 (by decide) (by omega)
  have h3 : (3 : (ZMod p)) ≠ 0 := by simpa using hn 3 (by decide) (by omega)
  obtain ⟨hp,hm,hl,hq⟩ := nonvanish v htr h2
  obtain ⟨x,z,y,hcurve,hgen⟩ := param (K := (ZMod p)) t B v ht he
    (by simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap (ZMod p) (RatFunc (ZMod p)))).mpr h2)
    (by simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap (ZMod p) (RatFunc (ZMod p)))).mpr h3)
    (div_ne_zero (pow_ne_zero 3 ht) hB) hp hm hl hq
  refine ⟨x,z,y,hcurve,top_unique ?_⟩
  rw [← RatFunc.adjoin_X (K := ZMod p), IntermediateField.adjoin_le_iff]
  exact Set.singleton_subset_iff.mpr hgen
