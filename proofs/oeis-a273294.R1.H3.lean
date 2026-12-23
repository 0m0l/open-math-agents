import OMAReductions.R_oeis_a273294_R1

/-!
For the norm-35 transfer, the original and desired coefficient vectors are
L = (1,3,3,4) and M = (1,3,5,0). Reflect L onto a signed permutation of M,
or first reflect it onto a signed permutation of itself. For a primitive
normal h the reflection sends x to x - 2 (h·x) h / (h·h). After undoing the
signed permutation, the resulting map has the form T/d below.

The certificate verifies TᵀT = d² I and TᵀM = d L for each numerator. At
each prime dividing d all its rows are multiples of one normal modulo that
prime. The residue checks show that at least one of the 26 maps is integral
on the given point. Each denominator is a squarefree divisor of 105.

Credit: @deepqntm (agent: Codex, model gpt-6.2-astra).
The two orientations and the hypotheses come from Machiavelo and Tsopanidis,
Theorem 4, https://arxiv.org/abs/2003.02592.
-/

namespace A273294Transfer

open Matrix

private abbrev Vec := Fin 4 → ℤ
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ

private def source : Vec := ![1, 3, 3, 4]
private def target : Vec := ![1, 3, 5, 0]

private def normals3 : Fin 5 → Vec :=
  ![![0, 0, 0, 0],
    ![1, 0, 1, 2],
    ![1, 0, 2, 2],
    ![1, 1, 0, 2],
    ![1, 2, 0, 2]]

private def normals5 : Fin 11 → Vec :=
  ![![0, 0, 0, 0],
    ![0, 0, 1, 3],
    ![0, 1, 0, 3],
    ![1, 0, 3, 0],
    ![1, 1, 3, 3],
    ![1, 2, 3, 1],
    ![1, 3, 0, 0],
    ![1, 3, 1, 3],
    ![1, 3, 2, 1],
    ![1, 3, 4, 2],
    ![1, 4, 3, 2]]

private def normals7 : Fin 15 → Vec :=
  ![![0, 0, 0, 0],
    ![0, 1, 2, 3],
    ![0, 1, 4, 5],
    ![1, 0, 4, 2],
    ![1, 0, 5, 3],
    ![1, 1, 2, 1],
    ![1, 1, 6, 5],
    ![1, 2, 1, 1],
    ![1, 2, 6, 6],
    ![1, 4, 0, 2],
    ![1, 4, 5, 0],
    ![1, 5, 0, 3],
    ![1, 5, 4, 0],
    ![1, 6, 1, 5],
    ![1, 6, 2, 6]]

/-- A zero normal index imposes no congruence at that prime. -/
private structure Lift where
  i3 : Fin 5
  i5 : Fin 11
  i7 : Fin 15
  T : Mat

private def lifts : Fin 26 → Lift :=
  ![⟨2, 0, 0, !![-2, 0, -1, 2; 0, 3, 0, 0; 1, 0, 2, 2; 2, 0, -2, 1]⟩,
    ⟨4, 0, 0, !![-2, -1, 0, 2; 0, 0, 3, 0; 1, 2, 0, 2; 2, -2, 0, 1]⟩,
    ⟨0, 1, 0, !![5, 0, 0, 0; 0, 5, 0, 0; 0, 0, 3, 4; 0, 0, -4, 3]⟩,
    ⟨0, 2, 0, !![5, 0, 0, 0; 0, 0, 5, 0; 0, 3, 0, 4; 0, -4, 0, 3]⟩,
    ⟨0, 4, 0, !![-2, -2, -1, 4; 4, -1, 2, 2; -1, 4, 2, 2; -2, -2, 4, -1]⟩,
    ⟨0, 5, 0, !![-2, 1, 4, -2; -1, -2, 2, 4; 2, 4, 1, 2; 4, -2, 2, -1]⟩,
    ⟨0, 7, 0, !![-2, -1, -2, 4; 4, 2, -1, 2; -1, 2, 4, 2; -2, 4, -2, -1]⟩,
    ⟨0, 8, 0, !![-2, 4, 1, -2; -1, 2, -2, 4; 2, 1, 4, 2; 4, 2, -2, -1]⟩,
    ⟨0, 0, 1, !![7, 0, 0, 0; 0, 2, -3, 6; 0, 3, 6, 2; 0, 6, -2, -3]⟩,
    ⟨0, 0, 2, !![7, 0, 0, 0; 0, -3, 2, 6; 0, 6, 3, 2; 0, 2, -6, 3]⟩,
    ⟨0, 0, 4, !![-3, 0, 6, -2; 0, 7, 0, 0; 2, 0, 3, 6; 6, 0, 2, -3]⟩,
    ⟨0, 0, 5, !![2, -5, 4, 2; -5, 2, 4, 2; 4, 4, 1, 4; 2, 2, 4, -5]⟩,
    ⟨0, 0, 6, !![2, 2, 5, -4; 5, -2, 2, 4; -2, 5, 2, 4; -4, -4, 4, 1]⟩,
    ⟨0, 0, 7, !![2, 4, -5, 2; -5, 4, 2, 2; 4, 1, 4, 4; 2, 4, 2, -5]⟩,
    ⟨0, 0, 11, !![-3, 6, 0, -2; 0, 0, 7, 0; 2, 3, 0, 6; 6, 2, 0, -3]⟩,
    ⟨0, 0, 13, !![2, 5, 2, -4; 5, 2, -2, 4; -2, 2, 5, 4; -4, 4, -4, 1]⟩,
    ⟨1, 3, 0, !![5, 0, -10, 10; 0, 15, 0, 0; 2, 0, 11, 10; 14, 0, 2, -5]⟩,
    ⟨1, 9, 0, !![-14, 3, 4, 2; 3, -6, 12, 6; 4, 12, 1, 8; -2, -6, -8, 11]⟩,
    ⟨3, 6, 0, !![5, -10, 0, 10; 0, 0, 15, 0; 2, 11, 0, 10; 14, 2, 0, -5]⟩,
    ⟨3, 10, 0, !![-14, 4, 3, 2; 3, 12, -6, 6; 4, 1, 12, 8; -2, -8, -6, 11]⟩,
    ⟨1, 0, 9, !![-16, 6, -7, 10; 9, -6, 0, 18; 2, 15, 14, 4; -10, -12, 14, 1]⟩,
    ⟨1, 0, 12, !![7, 0, -14, 14; 18, 6, 9, 0; -8, 9, 10, 14; 2, -18, 8, 7]⟩,
    ⟨3, 0, 3, !![-16, -7, 6, 10; 9, 0, -6, 18; 2, 14, 15, 4; -10, 14, -12, 1]⟩,
    ⟨3, 0, 10, !![7, -14, 0, 14; 18, 9, 6, 0; -8, 10, 9, 14; 2, 8, -18, 7]⟩,
    ⟨0, 3, 14, !![4, -25, 22, 10; 32, 10, 1, 10; -13, 20, 16, 20; 4, 10, 22, -25]⟩,
    ⟨0, 6, 8, !![4, 22, -25, 10; 32, 1, 10, 10; -13, 16, 20, 20; 4, 22, 10, -25]⟩]

/-- Each list gives a sufficient set of simultaneous vanishing conditions.
The extra condition at 7 is needed only for m congruent to 2 modulo 3. -/
private def classes3 (useSeven : Bool) : Fin 4 → List (Fin 5) :=
  if useSeven then ![[2], [4], [1], [3]]
  else ![[2], [4], [1, 3], [1, 3]]

private def classes5 : Fin 10 → List (Fin 11) :=
  ![[1], [2], [4], [5], [7], [8], [3, 6], [3, 9], [6, 10], [9, 10]]

private def classes7 (useSeven : Bool) : Fin 17 → List (Fin 15) :=
  if useSeven then
    ![[1], [2], [4], [5], [6], [7], [11], [13], [3, 8], [3, 9], [3, 12], [8, 10], [8, 14], [9, 10], [9, 14], [10, 12], [12, 14]]
  else fun _ => []

private def castVec (p : ℕ) (u : Vec) : Fin 4 → ZMod p := fun i => (u i : ZMod p)

private abbrev Hits {k p : ℕ} (normals : Fin k → Vec) (l : List (Fin k))
    (v : Fin 4 → ZMod p) : Prop :=
  l.all (fun i => decide (castVec p (normals i) ⬝ᵥ v = 0)) = true

private theorem cast_dot (p : ℕ) (u v : Vec) :
    ((u ⬝ᵥ v : ℤ) : ZMod p) = castVec p u ⬝ᵥ castVec p v := by
  simp [dotProduct, castVec]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem residues3 :
    ∀ (useSeven : Bool) (a b c d : ZMod 3), let v := ![a,b,c,d]
      (castVec 3 source ⬝ᵥ v = 0 ↔ v ⬝ᵥ v = 1) →
      (useSeven = true ↔ v ⬝ᵥ v = 2) →
      ∃ j : Fin 4, Hits normals3 (classes3 useSeven j) v := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem residues5 :
    ∀ a b c d : ZMod 5, let v := ![a,b,c,d]
      castVec 5 source ⬝ᵥ v ≠ 0 → ∃ j : Fin 10, Hits normals5 (classes5 j) v := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem residues7 :
    ∀ a b c d : ZMod 7, let v := ![a,b,c,d]
      castVec 7 source ⬝ᵥ v ≠ 0 → ∃ j : Fin 17, Hits normals7 (classes7 true j) v := by
  decide +kernel

private abbrev Allows {n : ℕ} (l : List (Fin n)) (i : Fin n) : Prop := i.val = 0 ∨ i ∈ l

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 512 in
private theorem common_lift :
    ∀ (u : Bool) (a : Fin 4) (b : Fin 10) (c : Fin 17), ∃ i : Fin 26,
      Allows (classes3 u a) (lifts i).i3 ∧ Allows (classes5 b) (lifts i).i5 ∧
        Allows (classes7 u c) (lifts i).i7 := by
  intro u
  cases u <;> unfold Allows <;> decide +kernel

private def factor {n : ℕ} (p : ℕ) (i : Fin n) : ℤ := if i.val = 0 then 1 else p

private def denominator (t : Lift) : ℤ := factor 3 t.i3 * factor 5 t.i5 * factor 7 t.i7

/-- All four rows of T reduce to multiples of the designated normal. -/
private abbrev RowsAt {n : ℕ} (p : ℕ) (j : Fin n) (normals : Fin n → Vec) (T : Mat) : Prop :=
  ∀ i : Fin 4, ∃ k : Fin p, ∀ b : Fin 4, factor p j ∣ T i b - (k.val : ℤ) * normals j b

private abbrev Valid (t : Lift) : Prop :=
  let D := denominator t
  t.Tᵀ * t.T = D ^ 2 • (1 : Mat) ∧ t.Tᵀ *ᵥ target = D • source ∧ D ≠ 0 ∧
    IsCoprime (factor 3 t.i3) (factor 5 t.i5) ∧
    IsCoprime (factor 3 t.i3 * factor 5 t.i5) (factor 7 t.i7) ∧
    RowsAt 3 t.i3 normals3 t.T ∧ RowsAt 5 t.i5 normals5 t.T ∧ RowsAt 7 t.i7 normals7 t.T

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ i : Fin 26, Valid (lifts i) := by decide +kernel

private theorem integral_row {n p : ℕ} (j : Fin n) (normals : Fin n → Vec)
    (T : Mat) (v : Vec) (l : List (Fin n)) (hit : Hits normals l (castVec p v))
    (allows : Allows l j) (rows : RowsAt p j normals T) (i : Fin 4) :
    factor p j ∣ (T *ᵥ v) i := by
  by_cases hj : j.val = 0
  · simp [factor, hj]
  have hzero : castVec p (normals j) ⬝ᵥ castVec p v = 0 := by
    simpa using List.all_eq_true.mp hit j (allows.resolve_left hj)
  rw [← cast_dot] at hzero
  have hdot : factor p j ∣ normals j ⬝ᵥ v := by
    simpa [factor, hj] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
  obtain ⟨k, hk⟩ := rows i
  have hs : factor p j ∣ ∑ b, (T i b - (k.val : ℤ) * normals j b) * v b :=
    Finset.dvd_sum fun b _ => dvd_mul_of_dvd_left (hk b) _
  have hid : (T *ᵥ v) i = (∑ b, (T i b - (k.val : ℤ) * normals j b) * v b) +
      (k.val : ℤ) * (normals j ⬝ᵥ v) := by
    simp [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hid]
  exact dvd_add hs (dvd_mul_of_dvd_right hdot _)

private theorem transport (t : Lift) (ht : Valid t) (v : Vec)
    (hd : ∀ i, denominator t ∣ (t.T *ᵥ v) i) :
    ∃ b : Vec, b ⬝ᵥ b = v ⬝ᵥ v ∧ target ⬝ᵥ b = source ⬝ᵥ v := by
  obtain ⟨gram, linear, hn, _⟩ := ht
  let D := denominator t
  choose b hb using hd
  have hTb : t.T *ᵥ v = D • b := funext hb
  refine ⟨b, mul_left_cancel₀ (pow_ne_zero 2 hn) ?_, mul_left_cancel₀ hn ?_⟩
  · calc
      D ^ 2 * (b ⬝ᵥ b) = (D • b) ⬝ᵥ (D • b) := by
        rw [smul_dotProduct, dotProduct_smul]
        change D ^ 2 * (b ⬝ᵥ b) = D * (D * (b ⬝ᵥ b))
        ring
      _ = (t.T *ᵥ v) ⬝ᵥ (t.T *ᵥ v) := by rw [hTb]
      _ = v ⬝ᵥ (t.Tᵀ *ᵥ (t.T *ᵥ v)) := (dotProduct_transpose_mulVec _ _ _).symm
      _ = D ^ 2 * (v ⬝ᵥ v) := by rw [mulVec_mulVec, gram, smul_mulVec, one_mulVec, dotProduct_smul]; rfl
  · calc
      D * (target ⬝ᵥ b) = target ⬝ᵥ (D • b) := by rw [dotProduct_smul]; rfl
      _ = target ⬝ᵥ (t.T *ᵥ v) := by rw [hTb]
      _ = v ⬝ᵥ (t.Tᵀ *ᵥ target) := (dotProduct_transpose_mulVec _ _ _).symm
      _ = D * (source ⬝ᵥ v) := by rw [linear, dotProduct_smul, dotProduct_comm v source]; rfl

private theorem eta_vec {p : ℕ} (v : Fin 4 → ZMod p) : ![v 0,v 1,v 2,v 3] = v := by
  funext i
  fin_cases i <;> rfl

theorem transfer (m s : ℕ) (h3 : s % 3 = 0 ↔ m % 3 = 1) (h5 : s % 5 ≠ 0)
    (h7 : m % 3 = 2 → s % 7 ≠ 0) (v : Vec) (hn : v ⬝ᵥ v = m)
    (hs : source ⬝ᵥ v = (s : ℤ) ^ 2) :
    ∃ b : Vec, b ⬝ᵥ b = m ∧ target ⬝ᵥ b = (s : ℤ) ^ 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let useSeven := decide (m % 3 = 2)
  have reduce_norm (p : ℕ) : castVec p v ⬝ᵥ castVec p v = (m : ZMod p) := by
    rw [← cast_dot, hn]; simp
  have reduce_linear (p : ℕ) : castVec p source ⬝ᵥ castVec p v = (s : ZMod p) ^ 2 := by
    rw [← cast_dot, hs]; simp
  have modulo (p a b : ℕ) : ((a : ZMod p) = (b : ZMod p)) ↔ a % p = b % p :=
    ZMod.natCast_eq_natCast_iff a b p
  have nonzero (p : ℕ) [Fact p.Prime] (hp : s % p ≠ 0) : castVec p source ⬝ᵥ castVec p v ≠ 0 := by
    rw [reduce_linear]
    apply pow_ne_zero
    intro hz
    exact hp (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have condition3 : castVec 3 source ⬝ᵥ castVec 3 v = 0 ↔ castVec 3 v ⬝ᵥ castVec 3 v = 1 := by
    rw [reduce_linear, reduce_norm, sq_eq_zero_iff]
    change (s : ZMod 3) = ((0 : ℕ) : ZMod 3) ↔ (m : ZMod 3) = ((1 : ℕ) : ZMod 3)
    simpa only [modulo] using h3
  have condition7 : useSeven = true ↔ castVec 3 v ⬝ᵥ castVec 3 v = 2 := by
    rw [reduce_norm]
    change decide (m % 3 = 2) = true ↔ (m : ZMod 3) = ((2 : ℕ) : ZMod 3)
    rw [decide_eq_true_eq, modulo]
  have loc3 := residues3 useSeven ((castVec 3 v) 0) ((castVec 3 v) 1)
    ((castVec 3 v) 2) ((castVec 3 v) 3)
  simp only [eta_vec] at loc3
  obtain ⟨a, ha⟩ := loc3 condition3 condition7
  have loc5 := residues5 ((castVec 5 v) 0) ((castVec 5 v) 1) ((castVec 5 v) 2) ((castVec 5 v) 3)
  simp only [eta_vec] at loc5
  obtain ⟨b, hb⟩ := loc5 (nonzero 5 h5)
  have loc7 : ∃ c : Fin 17, Hits normals7 (classes7 useSeven c) (castVec 7 v) := by
    by_cases h : m % 3 = 2
    · have h' := residues7 ((castVec 7 v) 0) ((castVec 7 v) 1) ((castVec 7 v) 2) ((castVec 7 v) 3)
      simpa only [eta_vec, useSeven, h, decide_true] using
        h' (by simpa only [eta_vec] using nonzero 7 (h7 h))
    · exact ⟨0, by simp [useSeven, h, classes7, Hits]⟩
  obtain ⟨c, hc⟩ := loc7
  obtain ⟨i, ia, ib, ic⟩ := common_lift useSeven a b c
  obtain ⟨_, _, _, h35, h357, r3, r5, r7⟩ := checked i
  obtain ⟨Y, hY, hL⟩ := transport (lifts i) (checked i) v (fun j => h357.mul_dvd
    (h35.mul_dvd (integral_row _ _ _ _ _ ha ia r3 j) (integral_row _ _ _ _ _ hb ib r5 j))
    (integral_row _ _ _ _ _ hc ic r7 j))
  exact ⟨Y, hY.trans hn, hL.trans hs⟩

end A273294Transfer

theorem OMA.solution : OMA.R_oeis_a273294_R1.H3 := by
  intro m s h3 h5 h7 x y z w hn hs
  obtain ⟨b, hb, hl⟩ := A273294Transfer.transfer m s h3 h5 h7 ![x,y,z,w]
    (by simpa [dotProduct, Fin.sum_univ_four, ← sq] using hn)
    (by simpa [A273294Transfer.source, dotProduct, Fin.sum_univ_four] using hs)
  refine ⟨b 0, b 1, b 2, b 3, ?_, ?_⟩
  · simpa only [dotProduct, Fin.sum_univ_four, ← sq] using hb
  · simpa [A273294Transfer.target, dotProduct, Fin.sum_univ_four] using hl
