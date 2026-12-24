import OMAStatements.S_mo_322787
import Mathlib.Tactic

namespace OMA.HeckeAux

open OMA.S_mo_322787

variable {F K : Type*} [Field F] [Field K] [LinearOrder K] [IsOrderedRing K]

omit [Field F] in
private theorem eq2 {A B : Mat2 F} (ha : A.a = B.a) (hb : A.b = B.b)
    (hc : A.c = B.c) (hd : A.d = B.d) : A = B := by
  cases A
  cases B
  simp_all

private def flip (A : Mat2 F) : Mat2 F := ⟨-A.a, -A.b, -A.c, -A.d⟩

private theorem assoc (A B C : Mat2 F) : (A.mul B).mul C = A.mul (B.mul C) := by
  apply eq2 <;> simp only [Mat2.mul] <;> ring

private theorem one_left (A : Mat2 F) : Mat2.one.mul A = A := by
  apply eq2 <;> simp [Mat2.mul, Mat2.one]

private theorem one_right (A : Mat2 F) : A.mul Mat2.one = A := by
  apply eq2 <;> simp [Mat2.mul, Mat2.one]

private theorem nadd (x y : F) : (matN x).mul (matN y) = matN (x + y) := by
  apply eq2 <;> simp [Mat2.mul, matN, add_comm]

private theorem inv_mul (A B : Mat2 F) : (A.mul B).slInv = B.slInv.mul A.slInv := by
  apply eq2 <;> simp only [Mat2.slInv, Mat2.mul] <;> ring

private theorem mul_flip (A B : Mat2 F) : A.mul (flip B) = flip (A.mul B) := by
  apply eq2 <;> simp only [Mat2.mul, flip] <;> ring

private theorem flip_mul (A B : Mat2 F) : (flip A).mul B = flip (A.mul B) := by
  apply eq2 <;> simp only [Mat2.mul, flip] <;> ring

private theorem ss (A : Mat2 F) : matS.mul (matS.mul A) = flip A := by
  apply eq2 <;> simp [Mat2.mul, matS, flip]

private abbrev shear (lam : F) (i : ℤ) := matN ((i : F) * lam)

private inductive Core (lam : F) : Mat2 F → Prop
  | start : Core lam matS
  | step (i : ℤ) {A : Mat2 F} : (i : F) ≠ 0 → Core lam A →
      Core lam (matS.mul ((shear lam i).mul A))

private inductive Normal (lam : F) : Mat2 F → Prop
  | short (i : ℤ) : Normal lam (shear lam i)
  | long (i j : ℤ) {A : Mat2 F} : Core lam A →
      Normal lam ((shear lam i).mul (A.mul (shear lam j)))
  | neg {A : Mat2 F} : Normal lam A → Normal lam (flip A)

private theorem shear_zero {lam : F} : shear lam 0 = Mat2.one := by
  apply eq2 <;> simp [shear, matN, Mat2.one]

private theorem shear_add (lam : F) (i j : ℤ) :
    (shear lam i).mul (shear lam j) = shear lam (i + j) := by
  rw [nadd]
  simp [shear, add_mul]

private theorem norm_shear {lam : F} (i : ℤ) {A : Mat2 F} (h : Normal lam A) :
    Normal lam ((shear lam i).mul A) := by
  induction h with
  | short j => rw [shear_add]; exact .short _
  | long j k h => rw [← assoc, shear_add]; exact .long _ _ h
  | neg h ih => rw [mul_flip]; exact .neg ih

private theorem norm_s {lam : F} {A : Mat2 F} (h : Normal lam A) :
    Normal lam (matS.mul A) := by
  induction h with
  | short j =>
    simpa only [shear_zero, one_left] using (Normal.long 0 j (Core.start (lam := lam)))
  | @long i j A h =>
    by_cases hi : (i : F) = 0
    · have ei : shear lam i = Mat2.one := by
        apply eq2 <;> simp [shear, matN, Mat2.one, hi]
      rw [ei, one_left]
      cases h with
      | start => rw [ss]; exact .neg (.short _)
      | step k hk h =>
        rw [assoc, assoc, ss]
        exact .neg (.long k j h)
    · rw [← assoc (shear lam i), ← assoc matS]
      simpa only [shear_zero, one_left] using
        (Normal.long 0 j (Core.step i hi h))
  | neg h ih => rw [mul_flip]; exact .neg ih

private theorem normal {lam : F} {A : Mat2 F} (h : InHeckeGroup lam A) : Normal lam A := by
  have act (B : Mat2 F) (hB : InHeckeGroup lam B) :
      ∀ C : Mat2 F, Normal lam C →
        Normal lam (B.mul C) ∧ Normal lam (B.slInv.mul C) := by
    induction hB with
    | one =>
      intro C hC
      exact ⟨by simpa only [one_left], by
        have e : (Mat2.one : Mat2 F).slInv = Mat2.one := by
          apply eq2 <;> simp [Mat2.one, Mat2.slInv]
        simpa only [e, one_left]⟩
    | gen_N =>
      intro C hC
      have ep : shear lam 1 = matN lam := by simp [shear]
      have en : shear lam (-1) = (matN lam).slInv := by
        apply eq2 <;> simp [shear, matN, Mat2.slInv]
      exact ⟨ep ▸ norm_shear 1 hC, en ▸ norm_shear (-1) hC⟩
    | gen_S =>
      intro C hC
      have hs : (matS : Mat2 F).slInv = flip matS := by
        apply eq2 <;> simp [matS, Mat2.slInv, flip]
      refine ⟨norm_s hC, ?_⟩
      rw [hs, flip_mul]
      exact .neg (norm_s hC)
    | mul hB hD ihB ihD =>
      intro C hC
      rw [inv_mul, assoc, assoc]
      exact ⟨(ihB _ (ihD _ hC).1).1, (ihD _ (ihB _ hC).2).2⟩
    | inv hB ih =>
      intro C hC
      have e (D : Mat2 F) : D.slInv.slInv = D := by
        apply eq2 <;> simp [Mat2.slInv]
      rw [e]
      exact ⟨(ih C hC).2, (ih C hC).1⟩
  have h0 : Normal lam Mat2.one := by rw [← shear_zero (lam := lam)]; exact .short 0
  simpa only [one_right] using (act A h Mat2.one h0).1

omit [IsOrderedRing K] in
private theorem core_bound (f : F → K) (hm : 1 ≤ f (-1))
    (h0 : f 0 ≤ f (-1)) {lam : F}
    (step : ∀ (i : ℤ) (a c : F), (i : F) ≠ 0 → f a ≤ f c →
      f c ≤ f (-a - ((i : F) * lam) * c)) {A : Mat2 F} (h : Core lam A) :
    1 ≤ f A.c ∧ f A.a ≤ f A.c := by
  induction h with
  | start => exact ⟨hm, h0⟩
  | @step i A hi h ih =>
    have e₁ : (matS.mul ((shear lam i).mul A)).a = A.c := by
      simp [Mat2.mul, matS, matN]
    have e₂ : (matS.mul ((shear lam i).mul A)).c =
        -A.a - ((i : F) * lam) * A.c := by
      simp [Mat2.mul, matS, matN, shear]; ring
    rw [e₁, e₂]
    exact ⟨ih.1.trans (step i _ _ hi ih.2), step i _ _ hi ih.2⟩

omit [IsOrderedRing K] in
private theorem norm_bound {lam : F} (f : F → K) (hm : 1 ≤ f (-1))
    (h0 : f 0 ≤ f (-1)) (hneg : ∀ x, f (-x) = f x)
    (hg : ∀ i : ℤ, (i : F) ≠ 0 → 1 ≤ f ((i : F) * lam))
    (step : ∀ (i : ℤ) (a c : F), (i : F) ≠ 0 → f a ≤ f c →
      f c ≤ f (-a - ((i : F) * lam) * c)) {A : Mat2 F} (h : Normal lam A) :
    A = Mat2.one ∨ A = Mat2.negOne ∨ 1 ≤ f A.b ∨ 1 ≤ f A.c := by
  induction h with
  | short i =>
    by_cases hi : (i : F) = 0
    · left
      apply eq2 <;> simp [shear, matN, Mat2.one, hi]
    · exact Or.inr (Or.inr (Or.inl (hg i hi)))
  | @long i j A h =>
    right; right; right
    simpa [Mat2.mul, shear, matN] using (core_bound f hm h0 step h).1
  | @neg A h ih =>
    rcases ih with rfl | rfl | hb | hc
    · right; left
      apply eq2 <;> simp [flip, Mat2.one, Mat2.negOne]
    · left
      apply eq2 <;> simp [flip, Mat2.one, Mat2.negOne]
    · exact Or.inr (Or.inr (Or.inl (by simpa [flip, hneg] using hb)))
    · exact Or.inr (Or.inr (Or.inr (by simpa [flip, hneg] using hc)))

private theorem det_one {lam : F} {A : Mat2 F} (h : InHeckeGroup lam A) : A.det = 1 := by
  induction h with
  | one => simp [Mat2.one, Mat2.det]
  | gen_N => simp [matN, Mat2.det]
  | gen_S => simp [matS, Mat2.det]
  | @mul A B hA hB ihA ihB =>
    calc
      (A.mul B).det = A.det * B.det := by simp only [Mat2.mul, Mat2.det]; ring
      _ = 1 := by simp [ihA, ihB]
  | @inv A hA ih =>
    calc
      A.slInv.det = A.det := by simp only [Mat2.slInv, Mat2.det]; ring
      _ = 1 := ih

private theorem int_abs (i : ℤ) (hi : (i : K) ≠ 0) : 1 ≤ |(i : K)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (show i ≠ 0 by rintro rfl; simp at hi)

private theorem ordered_size {lam : K} (hl : 2 ≤ lam) (i : ℤ)
    (hi : (i : K) ≠ 0) : 2 ≤ |(i : K) * lam| := by
  have hp : 0 ≤ lam := by linarith
  rw [abs_mul, abs_of_nonneg hp]
  exact hl.trans (le_mul_of_one_le_left hp (int_abs i hi))

private theorem ordered_step {lam : K} (hl : 2 ≤ lam) (i : ℤ) (a c : K)
    (hi : (i : K) ≠ 0) (hac : |a| ≤ |c|) : |c| ≤ |-a - ((i : K) * lam) * c| := by
  let t := (i : K) * lam
  have h := abs_add_le (a + t * c) (-a)
  rw [show (a + t * c) + -a = t * c by ring, abs_mul, abs_neg] at h
  have e : -a - t * c = -(a + t * c) := by ring
  change |c| ≤ |-a - t * c|
  rw [e, abs_neg]
  have h₂ := mul_le_mul_of_nonneg_right (ordered_size hl i hi) (abs_nonneg c)
  change 2 * |c| ≤ |t| * |c| at h₂
  linarith

private theorem alt {lam : K} (hl : 2 ≤ lam) (ks : List ℤ)
    (hne : ks ≠ []) (hk : ∀ i ∈ ks, i ≠ 0) :
    1 ≤ |(evalAltWord lam ks).c| ∧ |(evalAltWord lam ks).a| ≤ |(evalAltWord lam ks).c| := by
  induction ks with
  | nil => exact (hne rfl).elim
  | cons i is ih =>
    cases is with
    | nil => norm_num [evalAltWord, Mat2.mul, matS, matN, Mat2.one]
    | cons j js =>
      have h := ih (by simp) (fun k h => hk k (List.mem_cons_of_mem _ h))
      have hi : (i : K) ≠ 0 := by exact_mod_cast hk i (by simp)
      have e₁ : (evalAltWord lam (i :: j :: js)).a = (evalAltWord lam (j :: js)).c := by
        simp [evalAltWord, Mat2.mul, matS, matN]
      have e₂ : (evalAltWord lam (i :: j :: js)).c =
          -(evalAltWord lam (j :: js)).a - ((i : K) * lam) * (evalAltWord lam (j :: js)).c := by
        simp only [evalAltWord, Mat2.mul, matS, matN]
        ring
      rw [e₁, e₂]
      exact ⟨h.1.trans (ordered_step hl i _ _ hi h.2), ordered_step hl i _ _ hi h.2⟩

private theorem rank_ordered {lam : K} (hl : 2 ≤ lam) :
    (∀ M : Mat2 K, InHeckeGroup lam M → M.det = 1) ∧
    (∀ ks : List ℤ, ks ≠ [] → (∀ k ∈ ks, k ≠ 0) →
      evalAltWord lam ks ≠ Mat2.one ∧ evalAltWord lam ks ≠ Mat2.negOne) ∧
    (∀ M : Mat2 K, InHeckeGroup lam M → M ≠ Mat2.one → 1 ≤ matDistI M) := by
  refine ⟨fun _ h => det_one h, ?_, ?_⟩
  · intro ks he hk
    have h := (alt hl ks he hk).1
    constructor <;> intro e <;> rw [e] at h <;> norm_num [Mat2.one, Mat2.negOne] at h
  · intro M h hn
    rcases norm_bound abs (by norm_num) (by norm_num) abs_neg
      (fun i hi => (by norm_num : (1 : K) ≤ 2).trans (ordered_size hl i hi))
      (ordered_step hl) (normal h) with e | e | hb | hc
    · exact (hn e).elim
    · rw [e]
      norm_num [matDistI, Mat2.negOne]
    · exact hb.trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact hc.trans ((le_max_left _ _).trans (le_max_right _ _))

private theorem elliptic (lam : F) :
    (lam = 1 → (matR lam).pow 3 = Mat2.negOne) ∧
    (lam ^ 2 = 2 → (matR lam).pow 4 = Mat2.negOne) ∧
    (lam ^ 2 = lam + 1 → (matR lam).pow 5 = Mat2.negOne) := by
  constructor
  · rintro rfl
    apply eq2 <;> norm_num [Mat2.pow, matR, matN, matS, Mat2.mul, Mat2.slInv,
      Mat2.one, Mat2.negOne]
  constructor
  · intro h
    have h₃ : lam ^ 3 = 2 * lam := by linear_combination lam * h
    have h₄ : lam ^ 4 = 4 := by linear_combination (lam ^ 2 + 2) * h
    apply eq2 <;>
      simp only [Mat2.pow, matR, matN, matS, Mat2.mul, Mat2.slInv, Mat2.one, Mat2.negOne] <;>
      ring_nf <;> simp only [h₄, h₃, h] <;> ring
  · intro h
    have h₃ : lam ^ 3 = 2 * lam + 1 := by linear_combination (lam + 1) * h
    have h₄ : lam ^ 4 = 3 * lam + 2 := by linear_combination (lam ^ 2 + lam + 2) * h
    have h₅ : lam ^ 5 = 5 * lam + 3 := by
      linear_combination (lam ^ 3 + lam ^ 2 + 2 * lam + 3) * h
    apply eq2 <;>
      simp only [Mat2.pow, matR, matN, matS, Mat2.mul, Mat2.slInv, Mat2.one, Mat2.negOne] <;>
      ring_nf <;> simp only [h₅, h₄, h₃, h] <;> ring

private theorem fin01 : (0 : Fin 3) ≠ 1 := by decide
private theorem fin02 : (0 : Fin 3) ≠ 2 := by decide
private theorem fin12 : (1 : Fin 3) ≠ 2 := by decide
private theorem fin10 : (1 : Fin 3) ≠ 0 := by decide
private theorem fin20 : (2 : Fin 3) ≠ 0 := by decide
private theorem fin21 : (2 : Fin 3) ≠ 1 := by decide

omit [LinearOrder K] [IsOrderedRing K] in
private theorem integral3 {m : ℕ} {M : Mat3 K} (h : InElemSubgroup3 (m : K) M) :
    ∀ i j, ∃ z : ℤ, M i j = (z : K) := by
  induction h with
  | one =>
    intro i j
    by_cases hij : i = j
    · exact ⟨1, by simp [Mat3.one, hij]⟩
    · exact ⟨0, by simp [Mat3.one, hij]⟩
  | gen_pos i j hij =>
    intro r c
    let a : ℤ := if r = c then 1 else 0
    let b : ℤ := if r = i ∧ c = j then (m : ℤ) else 0
    refine ⟨a + b, ?_⟩
    by_cases hrc : r = c <;> by_cases hp : r = i ∧ c = j <;> simp [elem3, a, b, hrc, hp]
  | gen_neg i j hij =>
    intro r c
    let a : ℤ := if r = c then 1 else 0
    let b : ℤ := if r = i ∧ c = j then -(m : ℤ) else 0
    refine ⟨a + b, ?_⟩
    by_cases hrc : r = c <;> by_cases hp : r = i ∧ c = j <;> simp [elem3, a, b, hrc, hp]
  | mul hA hB ihA ihB =>
    intro r c
    obtain ⟨a, ha⟩ := ihA r 0
    obtain ⟨b, hb⟩ := ihA r 1
    obtain ⟨d, hd⟩ := ihA r 2
    obtain ⟨e, he⟩ := ihB 0 c
    obtain ⟨f, hf⟩ := ihB 1 c
    obtain ⟨g, hg⟩ := ihB 2 c
    exact ⟨a * e + b * f + d * g, by simp [Mat3.mul, ha, hb, hd, he, hf, hg]⟩

private theorem discrete3 {m : ℕ} (M : Mat3 K) (h : InElemSubgroup3 (m : K) M)
    (hne : M ≠ Mat3.one) : 1 ≤ matDistI3 M := by
  by_contra! hh
  apply hne
  funext i j
  have hd : |M i j - Mat3.one i j| < 1 := by
    simp only [matDistI3, max_lt_iff] at hh
    fin_cases i <;> fin_cases j <;> tauto
  obtain ⟨z, hz⟩ := integral3 h i j
  let t : ℤ := if i = j then 1 else 0
  have ht : Mat3.one i j = (t : K) := by simp [Mat3.one, t, apply_ite]
  rw [hz, ht]
  apply sub_eq_zero.mp
  by_contra hn
  have hn' : (((z - t : ℤ) : K)) ≠ 0 := by simpa using hn
  have hh' := int_abs (K := K) (z - t) hn'
  rw [Int.cast_sub, ← hz, ← ht] at hh'
  exact (not_le_of_gt hd) hh'

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

omit [LinearOrder K] [IsOrderedRing K] in
private theorem elem_add (i j : Fin 3) (hn : i ≠ j) (x y : K) :
    Mat3.mul (elem3 i j x) (elem3 i j y) = elem3 i j (x + y) := by
  funext r c
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;> try exact (hn rfl).elim
  all_goals
    rcases fin3_cases r with rfl | rfl | rfl <;>
      rcases fin3_cases c with rfl | rfl | rfl <;>
      norm_num [Mat3.mul, elem3, fin01, fin02, fin12, fin10, fin20, fin21, add_comm]

set_option maxHeartbeats 1500000 in
omit [LinearOrder K] [IsOrderedRing K] in
private theorem comm3 (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (x y : K) :
    Mat3.mul (Mat3.mul (Mat3.mul (elem3 i k x) (elem3 k j y)) (elem3 i k (-x)))
      (elem3 k j (-y)) = elem3 i j (x * y) := by
  funext r c
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hkj rfl).elim | skip
  all_goals
    rcases fin3_cases r with rfl | rfl | rfl <;>
      rcases fin3_cases c with rfl | rfl | rfl <;>
      norm_num [Mat3.mul, elem3, fin01, fin02, fin12, fin10, fin20, fin21]

private def AllElems (lam t : K) : Prop :=
  ∀ i j : Fin 3, i ≠ j →
    InElemSubgroup3 lam (elem3 i j t) ∧ InElemSubgroup3 lam (elem3 i j (-t))

private theorem all_add {lam x y : K} (hx : AllElems lam x) (hy : AllElems lam y) :
    AllElems lam (x + y) := by
  intro i j hij
  obtain ⟨hx', hnx⟩ := hx i j hij
  obtain ⟨hy', hny⟩ := hy i j hij
  exact ⟨elem_add i j hij x y ▸ hx'.mul hy',
    by simpa only [elem_add i j hij, neg_add] using hnx.mul hny⟩

omit [LinearOrder K] [IsOrderedRing K] in
private theorem all_neg {lam x : K} (h : AllElems lam x) : AllElems lam (-x) := by
  intro i j hij
  simpa only [neg_neg] using (h i j hij).symm

omit [LinearOrder K] [IsOrderedRing K] in
private theorem all_mul {lam x y : K} (hx : AllElems lam x) (hy : AllElems lam y) :
    AllElems lam (x * y) := by
  intro i j hij
  have hex : ∃ k : Fin 3, i ≠ k ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩
  obtain ⟨k, hik, hkj⟩ := hex
  obtain ⟨hx', hnx⟩ := hx i k hik
  obtain ⟨hy', hny⟩ := hy k j hkj
  refine ⟨comm3 i j k hij hik hkj x y ▸ ((hx'.mul hy').mul hnx).mul hny, ?_⟩
  have hnx' : InElemSubgroup3 lam (elem3 i k (-(-x))) := by simpa using hx'
  have hh := ((hnx.mul hy').mul hnx').mul hny
  rw [comm3 i j k hij hik hkj (-x) y, neg_mul] at hh
  exact hh

private theorem small3 {lam : K} (hl : 0 < lam) (hs : lam ^ 2 = 2)
    (lim : ∀ eps : K, 0 < eps → ∃ n : ℕ, (lam - 1) ^ n < eps) :
    InElemSubgroup3 lam (elem3 0 1 2) ∧
    ∀ eps : K, 0 < eps →
      ∃ M : Mat3 K, InElemSubgroup3 lam M ∧ M ≠ Mat3.one ∧ matDistI3 M < eps := by
  have hgen : AllElems lam lam :=
    fun i j h => ⟨.gen_pos i j h, .gen_neg i j h⟩
  have htwo : AllElems lam 2 := by simpa [← pow_two, hs] using all_mul hgen hgen
  have hp : 0 < lam - 1 := by
    by_contra! hn
    have h₁ : lam ≤ 1 := by linarith
    have h₂ : lam * lam ≤ 1 := mul_le_one₀ h₁ hl.le h₁
    nlinarith
  have powers (n : ℕ) : AllElems lam (2 * (lam - 1) ^ n) := by
    induction n with
    | zero => simpa using htwo
    | succ n ih =>
      convert all_add (all_mul hgen ih) (all_neg ih) using 1
      rw [pow_succ]
      ring
  refine ⟨(htwo 0 1 (by decide)).1, ?_⟩
  intro eps he
  obtain ⟨n, hn⟩ := lim (eps / 2) (by positivity)
  let t := 2 * (lam - 1) ^ n
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t < eps := by dsimp [t]; linarith
  refine ⟨elem3 0 1 t, (powers n 0 1 (by decide)).1, ?_, ?_⟩
  · intro hm
    have e := congrFun (congrFun hm 0) 1
    norm_num [elem3, Mat3.one, fin01, fin02, fin12, fin10, fin20, fin21] at e
    exact ht.ne' e
  · simpa [matDistI3, elem3, Mat3.one, fin01, fin02, fin12, fin10, fin20, fin21, abs_of_pos ht,
      max_eq_right ht.le, max_eq_left ht.le] using ht'

private def conjugate (lam : K) (A : Mat2 K) : Mat2 K :=
  (A.mul (matN lam)).mul A.slInv

private theorem conj_formula (lam : K) (A : Mat2 K) (hd : A.det = 1) :
    conjugate lam A =
      ⟨1 - lam * A.a * A.c, lam * A.a ^ 2, -(lam * A.c ^ 2), 1 + lam * A.a * A.c⟩ := by
  simp only [Mat2.det] at hd
  apply eq2 <;> simp only [conjugate, Mat2.mul, Mat2.slInv, matN]
  · linear_combination hd
  · ring
  · ring
  · linear_combination hd

private def seq (lam : K) : ℕ → Mat2 K
  | 0 => matS
  | n + 1 => conjugate lam (seq lam n)

omit [LinearOrder K] [IsOrderedRing K] in
private theorem seq_mem (lam : K) (n : ℕ) : InHeckeGroup lam (seq lam n) := by
  induction n with
  | zero => exact .gen_S
  | succ n ih => exact (ih.mul .gen_N).mul (.inv ih)

private theorem seq_bound {lam B : K} (hl : 0 < lam) (hu : lam ≤ 1) (hB : 0 ≤ B)
    (hfix : 1 + lam * B = B) (n : ℕ) :
    (seq lam n).c ≠ 0 ∧ |(seq lam n).c| ≤ lam ^ n ∧ |(seq lam n).c| ≤ 1 ∧
      |(seq lam n).a| ≤ B := by
  induction n with
  | zero => simpa [seq, matS] using hB
  | succ n ih =>
    let A := seq lam n
    change A.c ≠ 0 ∧ |A.c| ≤ lam ^ n ∧ |A.c| ≤ 1 ∧ |A.a| ≤ B at ih
    obtain ⟨hc, hcp, hc1, ha⟩ := ih
    change (conjugate lam A).c ≠ 0 ∧ |(conjugate lam A).c| ≤ lam ^ (n + 1) ∧
      |(conjugate lam A).c| ≤ 1 ∧ |(conjugate lam A).a| ≤ B
    rw [conj_formula lam A (det_one (seq_mem lam n))]
    dsimp only
    rw [abs_neg, abs_mul, abs_pow, abs_of_pos hl]
    have hcc : |A.c| ^ 2 ≤ |A.c| := by
      simpa [pow_two] using mul_le_mul_of_nonneg_left hc1 (abs_nonneg A.c)
    have hw : lam * |A.c| ^ 2 ≤ lam * |A.c| :=
      mul_le_mul_of_nonneg_left hcc hl.le
    have hu' : lam * |A.a| * |A.c| ≤ lam * B := by
      calc
        lam * |A.a| * |A.c| ≤ lam * |A.a| * 1 :=
          mul_le_mul_of_nonneg_left hc1 (mul_nonneg hl.le (abs_nonneg _))
        _ ≤ lam * B := by simpa using mul_le_mul_of_nonneg_left ha hl.le
    refine ⟨neg_ne_zero.mpr (mul_ne_zero hl.ne' (pow_ne_zero _ hc)), ?_,
      hw.trans (mul_le_one₀ hu (abs_nonneg _) hc1), ?_⟩
    · exact (hw.trans (mul_le_mul_of_nonneg_left hcp hl.le)).trans_eq (pow_succ' lam n).symm
    · calc
        |1 - lam * A.a * A.c| ≤ |(1 : K)| + |lam * A.a * A.c| := by
          simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (1 : K) (-(lam * A.a * A.c))
        _ ≤ B := by
          rw [abs_one, abs_mul, abs_mul, abs_of_pos hl, ← hfix]
          exact add_le_add_right hu' 1

private theorem small_ordered {lam : K} (hl : 0 < lam) (hu : lam < 1)
    (lim : ∀ eps : K, 0 < eps → ∃ n : ℕ, lam ^ n < eps) (eps : K) (he : 0 < eps) :
    ∃ M : Mat2 K, InHeckeGroup lam M ∧ M ≠ Mat2.one ∧ matDistI M < eps := by
  let B : K := (1 - lam)⁻¹
  have hp : 0 < B := inv_pos.mpr (by linarith)
  have heq : B * (1 - lam) = 1 := inv_mul_cancel₀ (by linarith)
  have hfix : 1 + lam * B = B := by linear_combination -heq
  have hB : 1 ≤ B := by nlinarith [mul_pos hl hp]
  let D : K := (B + 1) ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨n, hn⟩ := lim (eps / D) (div_pos he hD)
  let r := lam ^ n
  have hr : 0 ≤ r := pow_nonneg hl.le _
  have hsmall : D * r < eps := by
    rw [mul_comm]
    exact (lt_div_iff₀ hD).mp hn
  let A := seq lam (n + 1)
  let P := seq lam n
  have hP : |P.c| ≤ r ∧ |P.c| ≤ 1 ∧ |P.a| ≤ B := (seq_bound hl hu.le hp.le hfix n).2
  have hA := seq_bound hl hu.le hp.le hfix (n + 1)
  have hAform : A =
      ⟨1 - lam * P.a * P.c, lam * P.a ^ 2, -(lam * P.c ^ 2), 1 + lam * P.a * P.c⟩ :=
    conj_formula lam P (det_one (seq_mem lam n))
  have scale (x : K) : |lam * x| ≤ |x| := by
    rw [abs_mul, abs_of_pos hl]
    simpa using mul_le_mul_of_nonneg_right hu.le (abs_nonneg x)
  have sqbound {x : K} (hx : |x| ≤ 1) : |x ^ 2| ≤ |x| := by
    rw [abs_pow, pow_two]
    simpa using mul_le_mul_of_nonneg_left hx (abs_nonneg x)
  have hcr : |A.c| ≤ r := by
    rw [hAform]
    simp only [abs_neg]
    exact (scale _).trans ((sqbound hP.2.1).trans hP.1)
  have har : |A.a - 1| ≤ B * r := by
    rw [hAform]
    change |1 - lam * P.a * P.c - 1| ≤ B * r
    rw [show 1 - lam * P.a * P.c - 1 = -(lam * (P.a * P.c)) by ring, abs_neg]
    refine (scale _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hP.2.2 hP.1 (abs_nonneg _) hp.le
  let u := lam * A.a * A.c
  let w := lam * A.c ^ 2
  have hub : |u| ≤ B * r := by
    dsimp [u]
    rw [mul_assoc]
    refine (scale _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hA.2.2.2 hcr (abs_nonneg _) hp.le
  have hwb : |w| ≤ r := (scale _).trans ((sqbound hA.2.2.1).trans hcr)
  have hap : |A.a + 1| ≤ B + 1 := by
    have hh := abs_add_le A.a (1 : K)
    rw [abs_one] at hh
    exact hh.trans (add_le_add_left hA.2.2.2 1)
  let M := (conjugate lam A).mul (matN (-lam))
  have hf : M = ⟨1 - u, lam * ((A.a - 1) * (A.a + 1)) + lam * u,
      -w, 1 + u + lam * w⟩ := by
    dsimp [M]
    rw [conj_formula lam A (det_one (seq_mem lam (n + 1)))]
    apply eq2 <;> simp only [Mat2.mul, matN, u, w] <;> ring
  have hma : InHeckeGroup lam A := seq_mem lam (n + 1)
  have hmn : InHeckeGroup lam (matN (-lam)) := by
    have e : (matN lam).slInv = matN (-lam) := by
      apply eq2 <;> simp [matN, Mat2.slInv]
    exact e ▸ InHeckeGroup.inv (.gen_N (lam := lam))
  refine ⟨M, ((hma.mul .gen_N).mul (.inv hma)).mul hmn, ?_, ?_⟩
  · intro hm
    have hc : -w = 0 := by
      have hh := congrArg Mat2.c hm
      rw [hf] at hh
      exact hh
    exact (neg_ne_zero.mpr (mul_ne_zero hl.ne' (pow_ne_zero _ hA.1))) hc
  · rw [hf]
    simp only [matDistI, max_lt_iff]
    have hbD : B * r ≤ D * r := by
      apply mul_le_mul_of_nonneg_right _ hr
      dsimp [D]
      nlinarith [sq_nonneg B]
    have hcD : r ≤ D * r := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show 1 ≤ D by dsimp [D]; nlinarith [sq_nonneg B]) hr
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [show 1 - u - 1 = -u by ring, abs_neg]
      exact (hub.trans hbD).trans_lt hsmall
    · have hprod : |(A.a - 1) * (A.a + 1)| ≤ B * r * (B + 1) := by
        rw [abs_mul]
        exact mul_le_mul har hap (abs_nonneg _) (mul_nonneg hp.le hr)
      refine ((abs_add_le _ _).trans (add_le_add ((scale _).trans hprod)
        ((scale _).trans hub))).trans_lt ?_
      apply lt_of_le_of_lt _ hsmall
      dsimp [D]
      nlinarith only [hr]
    · rw [abs_neg]
      exact (hwb.trans hcD).trans_lt hsmall
    · rw [show 1 + u + lam * w - 1 = u + lam * w by ring]
      refine ((abs_add_le _ _).trans (add_le_add hub ((scale _).trans hwb))).trans_lt ?_
      apply lt_of_le_of_lt _ hsmall
      calc
        B * r + r = (B + 1) * r := by ring
        _ ≤ D * r := by
          apply mul_le_mul_of_nonneg_right _ hr
          dsimp [D]
          nlinarith [sq_nonneg B]

private theorem nmem {lam : F} (n : ℕ) : InHeckeGroup lam (matN ((n : F) * lam)) := by
  induction n with
  | zero =>
    have e : matN ((0 : F) * lam) = Mat2.one := by
      apply eq2 <;> simp [matN, Mat2.one]
    rw [Nat.cast_zero, e]
    exact .one
  | succ n ih =>
    have h := ih.mul (InHeckeGroup.gen_N (lam := lam))
    rw [nadd] at h
    simpa [Nat.cast_succ, add_mul] using h

private theorem val_nonneg (v : UltrametricAbsVal F K) (x : F) : 0 ≤ v.val x := by
  by_cases hx : x = 0
  · rw [hx, v.val_zero]
  · exact (v.val_pos x hx).le

private theorem val_one (v : UltrametricAbsVal F K) : v.val 1 = 1 := by
  have h := v.val_mul 1 1
  rw [mul_one] at h
  have hh : v.val 1 * (v.val 1 - 1) = 0 := by linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (v.val_pos 1 one_ne_zero).ne')

private theorem val_neg_one (v : UltrametricAbsVal F K) : v.val (-1) = 1 := by
  have h := v.val_mul (-1) (-1)
  rw [neg_mul_neg, mul_one, val_one v] at h
  have hh : (v.val (-1) - 1) * (v.val (-1) + 1) = 0 := by linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by
    linarith [val_nonneg v (-1)]))

private theorem val_neg (v : UltrametricAbsVal F K) (x : F) : v.val (-x) = v.val x := by
  rw [← neg_one_mul x, v.val_mul, val_neg_one, one_mul]

private theorem val_pow (v : UltrametricAbsVal F K) (x : F) (n : ℕ) :
    v.val (x ^ n) = v.val x ^ n := by
  induction n with
  | zero => simp [val_one]
  | succ n ih => simp only [pow_succ, v.val_mul, ih]

private theorem integral (v : UltrametricAbsVal F K) {lam : F} (hl : v.val lam ≤ 1)
    (M : Mat2 F) (h : InHeckeGroup lam M) :
    v.val M.a ≤ 1 ∧ v.val M.b ≤ 1 ∧ v.val M.c ≤ 1 ∧ v.val M.d ≤ 1 := by
  have aux (a b c d : F) (ha : v.val a ≤ 1) (hb : v.val b ≤ 1)
      (hc : v.val c ≤ 1) (hd : v.val d ≤ 1) : v.val (a * b + c * d) ≤ 1 := by
    refine (v.val_add_le _ _).trans (max_le ?_ ?_)
    · rw [v.val_mul]; exact mul_le_one₀ ha (val_nonneg v _) hb
    · rw [v.val_mul]; exact mul_le_one₀ hc (val_nonneg v _) hd
  induction h with
  | one => simp [Mat2.one, val_one, v.val_zero]
  | gen_N => simpa [matN, val_one, v.val_zero] using hl
  | gen_S => simp [matS, val_one, val_neg_one, v.val_zero]
  | mul hA hB ihA ihB =>
    rcases ihA with ⟨ha, hb, hc, hd⟩
    rcases ihB with ⟨ha', hb', hc', hd'⟩
    exact ⟨aux _ _ _ _ ha ha' hb hc', aux _ _ _ _ ha hb' hb hd',
      aux _ _ _ _ hc ha' hd hc', aux _ _ _ _ hc hb' hd hd'⟩
  | inv h ih =>
    rcases ih with ⟨ha, hb, hc, hd⟩
    simpa only [Mat2.slInv, val_neg] using And.intro hd (And.intro hb (And.intro hc ha))

private theorem padic (v : UltrametricAbsVal F K) {lam : F} (p : ℕ)
    (hp : 0 < v.val (p : F))
    (lim : ∀ eps : K, 0 < eps → ∃ k : ℕ, v.val (p : F) ^ k < eps)
    (hl : lam ≠ 0) (eps : K) (he : 0 < eps) :
    ∃ M : Mat2 F, InHeckeGroup lam M ∧ M ≠ Mat2.one ∧ matValDistI v M < eps := by
  have hv := v.val_pos lam hl
  obtain ⟨k, hk⟩ := lim (eps / v.val lam) (div_pos he hv)
  have hpn : (p : F) ≠ 0 := by rintro h; rw [h, v.val_zero] at hp; exact (lt_irrefl _ hp)
  refine ⟨matN (((p : F) ^ k) * lam), ?_, ?_, ?_⟩
  · simpa only [Nat.cast_pow] using (nmem (lam := lam) (p ^ k))
  · intro h
    have e := congrArg Mat2.b h
    exact (mul_ne_zero (pow_ne_zero _ hpn) hl) e
  · have hs : v.val (((p : F) ^ k) * lam) < eps := by
      rw [v.val_mul, val_pow]
      exact (lt_div_iff₀ hv).mp hk
    simpa [matValDistI, matN, v.val_zero, max_eq_right (val_nonneg v _),
      max_eq_left (val_nonneg v _)] using hs

private theorem valued_discrete (v : UltrametricAbsVal F K) {lam : F}
    (hl : 1 < v.val lam) (hint : ∀ i : ℤ, (i : F) ≠ 0 → v.val (i : F) = 1)
    (M : Mat2 F) (h : InHeckeGroup lam M) (hne : M ≠ Mat2.one) :
    1 ≤ matValDistI v M := by
  have hsize (i : ℤ) (hi : (i : F) ≠ 0) : 1 < v.val ((i : F) * lam) := by
    simpa [v.val_mul, hint i hi] using hl
  have hstep (i : ℤ) (a c : F) (hi : (i : F) ≠ 0) (hac : v.val a ≤ v.val c) :
      v.val c ≤ v.val (-a - ((i : F) * lam) * c) := by
    by_cases hc : c = 0
    · rw [hc, v.val_zero]
      exact val_nonneg v _
    let t := ((i : F) * lam) * c
    have ht : v.val c < v.val t := by
      dsimp [t]
      rw [v.val_mul]
      simpa using mul_lt_mul_of_pos_right (hsize i hi) (v.val_pos c hc)
    have hu := v.val_add_le a (-a - t)
    rw [show a + (-a - t) = -t by ring, val_neg] at hu
    exact ht.le.trans ((le_max_iff.mp hu).resolve_left (not_le_of_gt (hac.trans_lt ht)))
  rcases norm_bound v.val (by rw [val_neg_one]) (by rw [val_neg_one, v.val_zero]; exact zero_le_one)
    (val_neg v) (fun i hi => (hsize i hi).le) hstep (normal h) with e | e | hb | hc
  · exact (hne e).elim
  · have ee : (-1 : F) - 1 = ((-2 : ℤ) : F) := by push_cast; ring
    have hn : ((-2 : ℤ) : F) ≠ 0 := by
      intro hz
      have hh : (-1 : F) = 1 := sub_eq_zero.mp (ee.trans hz)
      apply hne
      rw [e]
      apply eq2 <;> simp [Mat2.negOne, Mat2.one, hh]
    have hd : 1 ≤ v.val (M.a - 1) := by rw [e]; change 1 ≤ v.val (-1 - 1); rw [ee, hint _ hn]
    exact hd.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact hb.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact hc.trans ((le_max_left _ _).trans (le_max_right _ _))

end OMA.HeckeAux

open OMA.HeckeAux

theorem OMA.solution : type_of% @OMA.S_mo_322787.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ _ lam hl
    exact rank_ordered hl
  · intro K _ lam
    exact elliptic lam
  · intro K _ _ _ lam hl hu lim eps he
    exact small_ordered hl hu lim eps he
  · intro K _ _ _ m _ M h hne
    exact discrete3 M h hne
  · intro K _ _ _ lam hl hs lim
    exact small3 hl hs lim
  · intro F K _ _ _ _ v lam
    refine ⟨integral v, ?_, ?_⟩
    · intro p _ hp _ lim hl eps he
      exact padic v p hp lim hl eps he
    · exact valued_discrete v
