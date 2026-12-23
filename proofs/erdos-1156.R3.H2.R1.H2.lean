import OMAReductions.R_erdos_1156_R3_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-1156.R2.H2.R1.H2.lean (via LTS Wiki)
-- This step has word for word the same statement as step erdos-1156.R2.H2.R1.H2,
-- which is already proved on main. The proof below is that proof, with only the target name changed.

namespace OMA.S_erdos_1156
open Filter Classical
noncomputable section
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
def powN (n : ℕ) (x : ℝ) := (n : ℝ) ^ x
def cutoff : ℕ := (fun m : ℕ => 2 ^ m)^[5] 10000
def err (n : ℕ) : ℝ := min (1/100) (1 / Real.log n)
def L (n : ℕ) : ℝ := Real.log n / Real.log 2
def g (n : ℕ) : ℝ := 2 * L n - 2 * Real.log (L n) / Real.log 2 - 2
def Win (n k : ℕ) : Prop :=
  2 ≤ k ∧ k ≤ n ∧ |(n : ℝ) / k - g n| ≤ 1 / Real.sqrt (L n)
def Base (n k : ℕ) : Prop := Win n (k+1)
variable {n : ℕ}
def pr (n : ℕ) (A : Graph n → Prop) : ℝ :=
  ((Finset.univ.filter A).card : ℝ) / (Fintype.card (Graph n) : ℝ)
theorem L1 {A B : Graph n → Prop} (h : ∀ G, A G → B G) :
    pr n A ≤ pr n B := by
  unfold pr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro G hG
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h G (Finset.mem_filter.mp hG).2⟩
theorem L2 (A B : Graph n → Prop) :
    pr n (fun G => A G ∨ B G) ≤ pr n A + pr n B := by
  unfold pr
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add, Nat.cast_le]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro G hG
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hG ⊢
  exact hG
def num {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
  ((s.filter P).card : ℝ)
def av {α : Type} (s : Finset α) (Z : α → ℝ) : ℝ :=
  (∑ a ∈ s, Z a) / s.card
def fiber {β : Type} (Y : Graph n → β) (b : β) :=
  Finset.univ.filter fun G => Y G = b
theorem L7 {α : Type} (s : Finset α) (P : α → Prop) :
    num s P = ∑ x ∈ s, if P x then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp [num]
theorem L11 (n : ℕ) : 0 ≤ err n := by
  have hh : 0 ≤ Real.log n := by
    by_cases hn : n = 0
    · simp [hn]
    exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  unfold err
  exact le_min (by norm_num) (by positivity)
def eps (n : ℕ) := err n / 100
abbrev Block (n : ℕ) := Finset (Fin n)
abbrev Fam (n : ℕ) := Finset (Block n)
abbrev Item (n : ℕ) := Fam n × Fam n
def indep (G : Graph n) (U : Block n) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v
def proper (G : Graph n) (P : Fam n) := ∀ U ∈ P, indep G U
def family (a : ℕ) (G : Graph n) : Fam n :=
  Finset.univ.filter fun U => U.card = a ∧ indep G U
def Y (a : ℕ) (G : Graph n) : ℝ := (family a G).card
def unionV (P : Fam n) : Block n := P.biUnion id
def leftV (P : Fam n) : Block n := Finset.univ \ unionV P
def disj (P : Fam n) : Prop := (P : Set (Block n)).Pairwise Disjoint
def d (a : ℕ) : ℝ := Nat.choose a 2
def nu (M a : ℕ) : ℝ := (Nat.choose M a : ℝ) * (2 : ℝ) ^ (-d a)
def pwr (a : ℕ) : ℝ := (2 : ℝ) ^ a
def allG (n : ℕ) : Finset (Graph n) := Finset.univ
def fibers (a : ℕ) (H : Fam n) := fiber (family a) H
def Sparse (n A : ℕ) (x : ℝ) : Prop :=
  |(A : ℝ) - g n| ≤ 5 ∧ nu n A = powN n x ∧ 504/1000 ≤ x ∧ x ≤ 996/1000
def bins (S : Block n) (k a : ℕ) : Finset (Fam n) :=
  Finset.univ.filter fun P =>
    disj P ∧ unionV P = S ∧ P.card = k ∧ ∀ U ∈ P, 1 ≤ U.card ∧ U.card ≤ a
def wt (z : ℝ) (i : ℕ) : ℝ := z^i * (2 : ℝ)^(-d i) / i.factorial
def Hpoly (c : ℕ) (z : ℝ) := ∑ i ∈ Finset.Icc 1 c, wt z i
def distSize (c : ℕ) (z : ℝ) (i : ℕ) := wt z i / Hpoly c z
def Saddle (M K c : ℕ) (z : ℝ) : Prop :=
  0 < z ∧ (∑ i ∈ Finset.Icc 1 c, (i : ℝ)*distSize c z i) = (M : ℝ)/K
def zeta (M K c : ℕ) := Classical.epsilon (Saddle M K c)
def S (M K c : ℕ) : ℝ :=
  let z := zeta M K c
  M * Real.log M - M - K * Real.log K + K + K * Real.log (Hpoly c z) - M * Real.log z
def topCount (M K c : ℕ) : ℝ := K * distSize c (zeta M K c) c
def Dscore (n M K c : ℕ) := S M K c - (topCount M K c)^2 / (2*nu n c)
abbrev Profile := ℕ → ℕ
def shapes (R : Block n) (K c : ℕ) (r : Profile) : Finset (Fam n) :=
  (bins R K c).filter fun P => ∀ i ∈ Finset.Icc 1 c,
    (P.filter fun U => U.card = i).card = r i
def edgesIn (c : ℕ) (r : Profile) : ℝ :=
  ∑ i ∈ Finset.Icc 1 c, (r i : ℝ) * d i
def multiplicity (M c : ℕ) (r : Profile) : ℝ :=
  M.factorial / (∏ i ∈ Finset.Icc 1 c, (i.factorial : ℝ) ^ (r i) * (r i).factorial)
def Rounded (n M K c : ℕ) (r : Profile) : Prop :=
  (∑ i ∈ Finset.Icc 1 c, r i) = K ∧ (∑ i ∈ Finset.Icc 1 c, i * r i) = M ∧
  (∀ i ∈ Finset.Icc 1 c, 0 < r i → |(i : ℝ) - (M : ℝ)/K| ≤ 10 * Real.sqrt (L n)) ∧
  (∀ i ∈ Finset.Icc 1 c, i ≠ M/K → i ≠ M/K+1 →
    r i = ⌊K * distSize c (zeta M K c) i⌋₊) ∧
  (∑ i ∈ Finset.Icc 1 c, |(r i : ℝ) - K * distSize c (zeta M K c) i|) ≤ (L n)^4
def Params (n M K c : ℕ) : Prop :=
  85*n ≤ 100*M ∧ M ≤ n ∧ 0 < K ∧
  |(M : ℝ)/K - g n| ≤ 1 ∧ 13/10 ≤ (c : ℝ) - M/(K : ℝ) ∧ (c : ℝ) - M/(K : ℝ) ≤ 3
def SubGaussian (M K c : ℕ) : Prop :=
  ∀ t : ℝ, (∑ i ∈ Finset.Icc 1 c, distSize c (zeta M K c) i *
    Real.exp (t * ((i : ℝ) - M/(K : ℝ)))) ≤ Real.exp (3*t^2/4)
def ProfileOK (n M K c : ℕ) (r : Profile) : Prop :=
  Rounded n M K c r ∧
  |Real.log (multiplicity M c r) - edgesIn c r * Real.log 2 - S M K c| ≤ (L n)^8
def Catalog (n : ℕ) : Prop :=
  ∀ M K c, Params n M K c → (∃! z, Saddle M K c z) ∧
    SubGaussian M K c ∧ ∃ r, ProfileOK n M K c r
structure Trial (n : ℕ) where
  C : Finset (Item n)
  term : Item n → Graph n → ℝ
  raw : Item n → ℝ
  norm : ℝ
  near : Item n → Item n → Prop
  farCost : Item n → Item n → ℝ
  nearCost : Item n → Item n → ℝ
  loss : ℝ
  cap : ℝ
def Trial.Z (T : Trial n) (G : Graph n) := ∑ i ∈ T.C, T.term i G
section Avoidance
variable {ι : Type} [Fintype ι]
def allOn (p : ι → ℝ) (U : Finset ι) := ∏ e ∈ U, p e
def probBits (p : ι → ℝ) (Q : Finset ι → Prop) : ℝ :=
  ∑ R ∈ Finset.univ with Q R, allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e))
def avoids {m : ℕ} (E : Fin m → Finset ι) (R : Finset ι) :=
  ∀ j, ¬ E j ⊆ R
def NoHits : Prop :=
  ∀ (α : Type) [Fintype α] (p : α → ℝ) (_ : ∀ e, 0 ≤ p e ∧ p e < 1)
    (m : ℕ) (E : Fin m → Finset α) (_ : ∀ i, (E i).Nonempty) (t : ℝ),
    0 ≤ t → t ≤ 1/4 →
    (∀ i, (∑ j ∈ Finset.univ with ¬ Disjoint (E i) (E j), allOn p (E j)) ≤ t) →
    let J := (Finset.univ : Finset (Fin m × Fin m)).filter
      fun ij => ij.1 < ij.2 ∧ ¬ Disjoint (E ij.1) (E ij.2)
    let cov := fun ij : Fin m × Fin m =>
      allOn p (E ij.1 ∪ E ij.2) - allOn p (E ij.1)*allOn p (E ij.2)
    let a := ∑ i, allOn p (E i)
    let sqs := ∑ i, (allOn p (E i))^2
    let L0 := Real.log (probBits p (avoids E))
    L0 ≤ -a + (∑ ij ∈ J, cov ij)/(1-2*t) ∧
    ∀ D ⊆ J,
      let corr := ∑ ij ∈ D,
        let U := E ij.1 ∪ E ij.2
        allOn p U * (∑ k ∈ Finset.univ with k ≠ ij.1 ∧ k ≠ ij.2 ∧ ¬ Disjoint (E k) U,
          allOn p (E k \ U))
      (-a) - 2*sqs + (∑ ij ∈ D, cov ij) - corr ≤ L0
theorem L30b_aux1 (p : ι → ℝ) (Q : Finset ι → Prop) :
    probBits p Q = ∑ R : Finset ι,
      if Q R then allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e)) else 0 :=
  Finset.sum_filter Q _
theorem L30b_aux2 (p : ι → ℝ) : probBits p (fun _ => True) = 1 := by
  have h := Finset.prod_add p (fun e => 1-p e) Finset.univ
  simpa [probBits,allOn,Finset.powerset_univ] using h.symm
theorem L30b_aux3 (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (R : Finset ι) :
    0 ≤ allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e)) :=
  mul_nonneg (Finset.prod_nonneg fun i _ => (hp i).1)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2.le)
theorem L30b_aux4 (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (Q : Finset ι → Prop) : 0 ≤ probBits p Q :=
  Finset.sum_nonneg (fun R _ => L30b_aux3 p hp R)
theorem L30b_aux5 (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {Q : Finset ι → Prop} (h : Q ∅) : 0 < probBits p Q := by
  unfold probBits
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun R _ => L30b_aux3 p hp R)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ ∅,h⟩))
  simp only [allOn,Finset.prod_empty,one_mul]
  exact Finset.prod_pos (fun i _ => sub_pos.mpr (hp i).2)
theorem L30b_aux6 (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {Q P : Finset ι → Prop} (h : ∀ R, Q R → P R) : probBits p Q ≤ probBits p P :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun R hR => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h R (Finset.mem_filter.mp hR).2⟩)
    (fun R _ _ => L30b_aux3 p hp R)
theorem L30b_aux7 (p : ι → ℝ) {Q P : Finset ι → Prop} (h : ∀ R, P R → Q R) :
    probBits p (fun R => Q R ∧ ¬ P R) = probBits p Q - probBits p P := by
  rw [L30b_aux1,L30b_aux1,L30b_aux1,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro R _
  by_cases hP : P R
  · simp [hP,h R hP]
  simp [hP]
theorem L30b_aux8 {β : Type} (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {Q : Finset ι → Prop} {s : Finset β} {P : β → Finset ι → Prop}
    (h : ∀ R, Q R → ∃ i ∈ s, P i R) :
    probBits p Q ≤ ∑ i ∈ s, probBits p (P i) := by
  simp_rw [L30b_aux1]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_le_sum
  intro R _
  have hw := L30b_aux3 p hp R
  have hn (i : β) (_ : i ∈ s) :
      0 ≤ if P i R then allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e)) else 0 := by
    split <;> first | assumption | exact le_rfl
  split
  next hQ =>
    obtain ⟨i, hi, hi'⟩ := h R hQ
    simpa only [if_pos hi'] using Finset.single_le_sum hn hi
  exact Finset.sum_nonneg hn
theorem L30b_aux9 {β : Type} (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {Q : Finset ι → Prop} {s : Finset β} {P : β → Finset ι → Prop}
    (h : ∀ i ∈ s, ∀ R, P i R → Q R)
    (h' : ∀ i ∈ s, ∀ j ∈ s, ∀ R, P i R → P j R → i = j) :
    (∑ i ∈ s, probBits p (P i)) ≤ probBits p Q := by
  simp_rw [L30b_aux1]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_le_sum
  intro R _
  by_cases ha : ∃ i ∈ s, P i R
  · obtain ⟨i, hi, hi'⟩ := ha
    rw [Finset.sum_eq_single_of_mem i hi, if_pos (h i hi R hi'), if_pos hi']
    intro j hj hji
    exact if_neg (fun hj' => hji (h' j hj i hi R hj' hi'))
  push Not at ha
  rw [Finset.sum_eq_zero (fun j hj => if_neg (ha j hj))]
  split
  · exact L30b_aux3 p hp R
  exact le_rfl
theorem L30b_aux10 (p : ι → ℝ) (e : ι) (Q : Finset ι → Prop) :
    probBits p (fun R => e ∈ R ∧ Q R) =
      p e * probBits p (fun R => Q (insert e R)) := by
  let s := (Finset.univ : Finset ι).erase e
  have he : e ∉ s := by simp [s]
  have hs : (Finset.univ : Finset (Finset ι)) = (insert e s).powerset := by
    rw [show insert e s = Finset.univ from Finset.insert_erase (Finset.mem_univ _),
      Finset.powerset_univ]
  rw [L30b_aux1,L30b_aux1,hs,Finset.sum_powerset_insert he,
    Finset.sum_powerset_insert he,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro R hR
  have h : e ∉ R := fun h => he (Finset.mem_powerset.mp hR h)
  have h' : e ∉ Finset.univ \ insert e R := by simp
  have hsd : Finset.univ \ R = insert e (Finset.univ \ insert e R) := by
    ext a
    by_cases h1 : a = e <;> simp [h1,h]
  by_cases hQ : Q (insert e R)
  · simp only [Finset.mem_insert_self, h, hQ, and_true, false_and,
      if_true,if_false,Finset.insert_idem,zero_add, allOn, Finset.prod_insert h]
    rw [hsd, Finset.prod_insert h']
    ring
  · simp [h,hQ]
theorem L30b_aux11 (p : ι → ℝ) (U : Finset ι) (Q : Finset ι → Prop) :
    probBits p (fun R => U ⊆ R ∧ Q R) =
      allOn p U * probBits p (fun R => Q (R ∪ U)) := by
  induction U using Finset.induction_on generalizing Q with
  | empty => simp [allOn]
  | @insert e U he ih =>
    have h : (fun R => insert e U ⊆ R ∧ Q R) = (fun R => e ∈ R ∧ (U ⊆ R ∧ Q R)) := by
      funext R
      simp [Finset.insert_subset_iff, and_assoc]
    rw [h, L30b_aux10]
    have h' : (fun R => U ⊆ insert e R ∧ Q (insert e R)) =
        (fun R => U ⊆ R ∧ Q (insert e R)) := by
      funext R
      have hu : U ⊆ insert e R ↔ U ⊆ R := by
        constructor
        · intro h a ha
          exact (Finset.mem_insert.mp (h ha)).resolve_left (by rintro rfl; contradiction)
        · intro h a ha
          exact Finset.mem_insert_of_mem (h ha)
      rw [hu]
    rw [h',ih]
    simp [allOn, Finset.prod_insert he, mul_assoc]
omit [Fintype ι] in
theorem L30b_aux12 (p : ι → ℝ) (U V : Finset ι) :
    allOn p U * allOn p (V \ U) = allOn p (U ∪ V) := by
  have h : Disjoint U (V \ U) :=
    Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha)
  unfold allOn
  rw [← Finset.prod_union h,Finset.union_sdiff_self_eq_union]
omit [Fintype ι] in
theorem L30b_aux13 (U V R : Finset ι) : V ⊆ R ∪ U ↔ V \ U ⊆ R := by
  constructor
  · intro h i hi
    exact (Finset.mem_union.mp (h (Finset.mem_sdiff.mp hi).1)).resolve_right
      (Finset.mem_sdiff.mp hi).2
  · intro h i hi
    by_cases hi' : i ∈ U
    · exact Finset.mem_union_right _ hi'
    exact Finset.mem_union_left _ (h (Finset.mem_sdiff.mpr ⟨hi,hi'⟩))
theorem L30b_aux14 (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (G : Finset ι → Prop) (hd : ∀ R T, R ⊆ T → G T → G R) (U : Finset ι) :
    probBits p (fun R => U ⊆ R ∧ G R) ≤ allOn p U * probBits p G := by
  rw [L30b_aux11]
  exact mul_le_mul_of_nonneg_left (L30b_aux6 p hp
    (fun R h => hd R _ Finset.subset_union_left h)) (Finset.prod_nonneg fun i _ => (hp i).1)
theorem L30b_aux15 (p : ι → ℝ) (U V : Finset ι) (G : Finset ι → Prop)
    (h : ∀ W ⊆ U ∪ V, ∀ R, G (R ∪ W) = G R) :
    let P := fun R => V ⊆ R ∪ U ∧ G R ∧ ¬ V ⊆ R
    allOn p U * probBits p P =
      (allOn p (U ∪ V) - allOn p U * allOn p V) * probBits p G := by
  intro P
  have he : P = (fun R => (V \ U ⊆ R ∧ G R) ∧ ¬ (V ⊆ R ∧ G R)) := by
    funext R
    unfold P
    rw [L30b_aux13]
    apply propext; tauto
  have h₁ : (fun R => G (R ∪ (V \ U))) = G :=
    funext (h _ (fun _ ha => Finset.mem_union_right _ (Finset.mem_sdiff.mp ha).1))
  have h₂ : (fun R => G (R ∪ V)) = G := funext (h _ Finset.subset_union_right)
  rw [he,L30b_aux7 p (by
      intro R hR
      exact ⟨fun i hi => hR.1 (Finset.mem_sdiff.mp hi).1,hR.2⟩),
    L30b_aux11,L30b_aux11,h₁,h₂,← L30b_aux12]
  ring
theorem L30b_aux16 (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (U V W : Finset ι) (G : Finset ι → Prop) (hd : ∀ R T, R ⊆ T → G T → G R) :
    allOn p U * probBits p (fun R => V ⊆ R ∪ U ∧ G R ∧ ¬ V ⊆ R ∧ W ⊆ R ∪ U) ≤
      allOn p (U ∪ V) * allOn p (W \ (U ∪ V)) * probBits p G := by
  have he := L30b_aux14 p hp G hd ((V ∪ W) \ U)
  have hf := L30b_aux6 p hp (Q := fun R => V ⊆ R ∪ U ∧ G R ∧ ¬ V ⊆ R ∧ W ⊆ R ∪ U)
    (P := fun R => (V ∪ W) \ U ⊆ R ∧ G R)
    (fun R h => ⟨(L30b_aux13 _ _ _).mp (Finset.union_subset_iff.mpr ⟨h.1,h.2.2.2⟩),h.2.1⟩)
  refine (mul_le_mul_of_nonneg_left (hf.trans he)
    (show 0 ≤ allOn p U from Finset.prod_nonneg fun i _ => (hp i).1)).trans_eq ?_
  rw [← mul_assoc,L30b_aux12,L30b_aux12,Finset.union_assoc]
theorem L30b_aux17 {m : ℕ} (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (E : Fin m → Finset ι) (t : ℝ)
    (ht : ∀ i, (∑ j ∈ Finset.univ with ¬ Disjoint (E i) (E j), allOn p (E j)) ≤ t)
    (i j : Fin m) :
    let C (R : Finset ι) := ∀ k, i < k → ¬ E k ⊆ R
    let G (R : Finset ι) := ∀ k, i < k → Disjoint (E k) (E i ∪ E j) → ¬ E k ⊆ R
    (1 - 2*t) * probBits p G ≤ probBits p C ∧ probBits p C ≤ probBits p G := by
  intro C G
  let N (l : Fin m) := Finset.univ.filter fun k => ¬ Disjoint (E l) (E k)
  have hCG (R : Finset ι) (hR : C R) : G R := fun k hk _ => hR k hk
  have hd (R T : Finset ι) (h : R ⊆ T) (hT : G T) : G R :=
    fun k hk hd hu => hT k hk hd (hu.trans h)
  have hn : (∑ k ∈ N i ∪ N j, allOn p (E k)) ≤ 2*t := by
    have hn' := Finset.sum_union_inter (s₁ := N i) (s₂ := N j) (f := fun k => allOn p (E k))
    have hx : 0 ≤ ∑ k ∈ N i ∩ N j, allOn p (E k) :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun e _ => (hp e).1
    have hi : (∑ k ∈ N i, allOn p (E k)) ≤ t := ht i
    have hj : (∑ k ∈ N j, allOn p (E k)) ≤ t := ht j
    linarith only [hn',hx,hi,hj]
  have h : probBits p (fun R => G R ∧ ¬ C R) ≤ 2*t * probBits p G := by
    refine le_trans (L30b_aux8 p hp (s := N i ∪ N j)
      (P := fun k R => E k ⊆ R ∧ G R) ?_) ?_
    · rintro R ⟨hr,hc⟩
      unfold C at hc
      push Not at hc
      obtain ⟨k,hk,hk'⟩ := hc
      refine ⟨k,?_,hk',hr⟩
      have hu : ¬ Disjoint (E k) (E i ∪ E j) := fun h => hr k hk h hk'
      simp only [Finset.disjoint_union_right] at hu
      simp only [N,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases h : Disjoint (E i) (E k)
      · exact Or.inr fun h' => hu ⟨h.symm,h'.symm⟩
      exact Or.inl h
    refine (Finset.sum_le_sum (fun k _ => L30b_aux14 p hp G hd (E k))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hn (L30b_aux4 p hp _)
  rw [L30b_aux7 p hCG] at h
  exact ⟨by linarith only [h],L30b_aux6 p hp hCG⟩
theorem L30b_aux18 {m : ℕ} (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (E : Fin m → Finset ι) (t : ℝ) (ht' : t ≤ 1/4)
    (ht : ∀ i, (∑ j ∈ Finset.univ with ¬ Disjoint (E i) (E j), allOn p (E j)) ≤ t)
    (i j : Fin m) :
    let C (R : Finset ι) := ∀ k, i < k → ¬ E k ⊆ R
    let G (R : Finset ι) := ∀ k, i < k → Disjoint (E k) (E i ∪ E j) → ¬ E k ⊆ R
    let P (R : Finset ι) := E j ⊆ R ∪ E i ∧ G R ∧ ¬ E j ⊆ R
    let A (R : Finset ι) := P R ∧ ∀ k, i < k → k ≠ j → ¬ E k ⊆ R ∪ E i
    let cov := allOn p (E i ∪ E j) - allOn p (E i) * allOn p (E j)
    let corr := allOn p (E i ∪ E j) * (∑ k ∈ Finset.univ with
      k ≠ i ∧ k ≠ j ∧ ¬ Disjoint (E k) (E i ∪ E j), allOn p (E k \ (E i ∪ E j)))
    allOn p (E i) * probBits p P ≤ cov / (1-2*t) * probBits p C ∧
      (cov-corr) * probBits p C ≤ allOn p (E i) * probBits p A := by
  intro C G P A cov corr
  have hd (R T : Finset ι) (h : R ⊆ T) (hT : G T) : G R :=
    fun k hk hdis hu => hT k hk hdis (hu.trans h)
  have hg (W : Finset ι) (hw : W ⊆ E i ∪ E j) (R : Finset ι) : G (R ∪ W) = G R := by
    apply propext
    refine ⟨hd _ _ Finset.subset_union_left,?_⟩
    intro h k hk hdis hu
    apply h k hk hdis
    intro e he
    exact (Finset.mem_union.mp (hu he)).resolve_right
      (fun he' => Finset.disjoint_left.mp hdis he (hw he'))
  have he : allOn p (E i) * probBits p P = cov * probBits p G :=
    L30b_aux15 p (E i) (E j) G hg
  have hCg : (1 - 2*t) * probBits p G ≤ probBits p C ∧ probBits p C ≤ probBits p G :=
    L30b_aux17 p hp E t ht i j
  have hpi : 0 ≤ allOn p (E i) := Finset.prod_nonneg (fun e _ => (hp e).1)
  constructor
  · rw [he]
    have hden : 0 < 1-2*t := by linarith only [ht']
    by_cases hc : 0 ≤ cov
    · rw [div_mul_eq_mul_div,le_div_iff₀ hden]
      linarith only [mul_le_mul_of_nonneg_left hCg.1 hc]
    have hzero : probBits p G = 0 := by
      apply le_antisymm _ (L30b_aux4 p hp G)
      by_contra! h
      exact (mul_neg_of_neg_of_pos (lt_of_not_ge hc) h).not_ge
        (he ▸ mul_nonneg hpi (L30b_aux4 p hp P))
    have hzero' := le_antisymm (hCg.2.trans hzero.le) (L30b_aux4 p hp C)
    simp [hzero,hzero']
  let T := Finset.univ.filter fun k => k ≠ i ∧ k ≠ j ∧ ¬ Disjoint (E k) (E i ∪ E j)
  have hA (R : Finset ι) (h : A R) : P R := h.1
  have hsum : probBits p (fun R => P R ∧ ¬ A R) ≤
      ∑ k ∈ T, probBits p (fun R => E j ⊆ R ∪ E i ∧ G R ∧ ¬ E j ⊆ R ∧ E k ⊆ R ∪ E i) := by
    apply L30b_aux8 p hp
    rintro R ⟨hr,ha⟩
    have hk : ¬ ∀ k, i < k → k ≠ j → ¬ E k ⊆ R ∪ E i := fun h => ha ⟨hr,h⟩
    push Not at hk
    obtain ⟨k,hik,hkj,hkr⟩ := hk
    refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hik.ne',hkj,?_⟩,hr.1,hr.2.1,hr.2.2,hkr⟩
    intro hdis
    exact (show G (R ∪ E i) by rw [hg _ Finset.subset_union_left]; exact hr.2.1) k hik hdis hkr
  rw [L30b_aux7 p hA] at hsum
  have loss : allOn p (E i) * (probBits p P - probBits p A) ≤ corr * probBits p G := by
    refine (mul_le_mul_of_nonneg_left hsum hpi).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun k _ => L30b_aux16 p hp (E i) (E j) (E k) G hd)).trans_eq ?_
    rw [← Finset.sum_mul,← Finset.mul_sum]
  rcases le_total 0 (cov-corr) with h|h
  · exact (mul_le_mul_of_nonneg_left hCg.2 h).trans (by linarith only [loss,he])
  exact (mul_nonpos_of_nonpos_of_nonneg h (L30b_aux4 p hp C)).trans
    (mul_nonneg hpi (L30b_aux4 p hp A))
set_option maxHeartbeats 1200000 in
theorem L30b_aux19 {m : ℕ} (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (E : Fin m → Finset ι) (t : ℝ) (ht' : t ≤ 1/4)
    (ht : ∀ i, (∑ j ∈ Finset.univ with ¬ Disjoint (E i) (E j), allOn p (E j)) ≤ t)
    (i : Fin m) (D : Finset (Fin m))
    (hD : ∀ j ∈ D, i < j) :
    let C (R : Finset ι) := ∀ k, i < k → ¬ E k ⊆ R
    let N := Finset.univ.filter fun j => i < j ∧ ¬ Disjoint (E i) (E j)
    let cov (j : Fin m) := allOn p (E i ∪ E j) - allOn p (E i) * allOn p (E j)
    let corr (j : Fin m) := allOn p (E i ∪ E j) * (∑ k ∈ Finset.univ with
      k ≠ i ∧ k ≠ j ∧ ¬ Disjoint (E k) (E i ∪ E j), allOn p (E k \ (E i ∪ E j)))
    let change := allOn p (E i) * probBits p C - probBits p (fun R => E i ⊆ R ∧ C R)
    change ≤ (∑ j ∈ N, cov j) / (1-2*t) * probBits p C ∧
      ((∑ j ∈ D, cov j) - ∑ j ∈ D, corr j) * probBits p C ≤ change := by
  intro C N cov corr change
  let G (j : Fin m) (R : Finset ι) :=
    ∀ k, i < k → Disjoint (E k) (E i ∪ E j) → ¬ E k ⊆ R
  let P (j : Fin m) (R : Finset ι) := E j ⊆ R ∪ E i ∧ G j R ∧ ¬ E j ⊆ R
  let A (j : Fin m) (R : Finset ι) := P j R ∧ ∀ k, i < k → k ≠ j → ¬ E k ⊆ R ∪ E i
  let Q (R : Finset ι) := C R ∧ ¬ C (R ∪ E i)
  have hj (j : Fin m) :
      allOn p (E i) * probBits p (P j) ≤ cov j / (1-2*t) * probBits p C ∧
      (cov j-corr j) * probBits p C ≤ allOn p (E i) * probBits p (A j) :=
    L30b_aux18 p hp E t ht' ht i j
  have hpi : 0 ≤ allOn p (E i) := Finset.prod_nonneg fun e _ => (hp e).1
  have hQ : probBits p Q = probBits p C - probBits p (fun R => C (R ∪ E i)) :=
    L30b_aux7 p (fun R hr k hk hu => hr k hk (hu.trans Finset.subset_union_left))
  have he : change = allOn p (E i) * probBits p Q := by
    unfold change
    rw [hQ,L30b_aux11,mul_sub]
  rw [he]
  constructor
  · have hm : probBits p Q ≤ ∑ j ∈ N, probBits p (P j) := by
      apply L30b_aux8 p hp
      rintro R ⟨hc,hn⟩
      unfold C at hn
      push Not at hn
      obtain ⟨j,hij,hj⟩ := hn
      refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,?_⟩,
        hj,(fun k hk _ => hc k hk),hc j hij⟩
      intro hd
      apply hc j hij
      intro e he
      exact (Finset.mem_union.mp (hj he)).resolve_right
        (fun h => Finset.disjoint_left.mp hd h he)
    refine (mul_le_mul_of_nonneg_left hm hpi).trans ?_
    rw [Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (hj j).1
  have hm : (∑ j ∈ D, probBits p (A j)) ≤ probBits p Q := by
    apply L30b_aux9 p hp
    · intro j hj R hr
      refine ⟨?_,fun h => h j (hD j hj) hr.1.1⟩
      intro k hk hu
      by_cases he : k = j
      · subst k; exact hr.1.2.2 hu
      exact hr.2 k hk he (hu.trans Finset.subset_union_left)
    intro j hj k hk R hr hr'
    by_contra hne
    exact hr.2 k (hD k hk) (Ne.symm hne) hr'.1.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hpi)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (hj j).2
theorem L30b_aux20 (x a : ℝ) (hx : 0 ≤ x) (h : x ≤ a) (ha : a ≤ 1/4) :
    Real.log (1-x) ≤ -x ∧ -x - 2*a^2 ≤ Real.log (1-x) := by
  have hx' : 0 < 1-x := by linarith
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hx')
  rw [Real.log_inv,le_sub_iff_add_le,← one_div,le_div_iff₀ hx'] at he
  constructor
  · linarith only [Real.log_le_sub_one_of_pos hx']
  have h1 : -x - 2*x^2 ≤ Real.log (1-x) := by
    apply le_of_mul_le_mul_right _ hx'
    linarith only [he,mul_le_mul_of_nonneg_right (show x ≤ 1/2 by linarith) (sq_nonneg x)]
  nlinarith only [h1,h,hx]
set_option maxHeartbeats 900000 in
theorem L30b_aux21 {m : ℕ} (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (E : Fin m → Finset ι) (hne : ∀ i, (E i).Nonempty)
    (t : ℝ) (ht' : t ≤ 1/4)
    (ht : ∀ i, (∑ j ∈ Finset.univ with ¬ Disjoint (E i) (E j), allOn p (E j)) ≤ t)
    (i : Fin m) (D : Finset (Fin m)) (hD : ∀ j ∈ D, i < j) :
    let F (l : ℕ) := Real.log (probBits p (fun R => ∀ k : Fin m, l ≤ k.val → ¬ E k ⊆ R))
    let N := Finset.univ.filter fun j => i < j ∧ ¬ Disjoint (E i) (E j)
    let cov (j : Fin m) := allOn p (E i ∪ E j) - allOn p (E i) * allOn p (E j)
    let corr (j : Fin m) := allOn p (E i ∪ E j) * (∑ k ∈ Finset.univ with
      k ≠ i ∧ k ≠ j ∧ ¬ Disjoint (E k) (E i ∪ E j), allOn p (E k \ (E i ∪ E j)))
    F i.val - F (i.val+1) ≤ -allOn p (E i) + (∑ j ∈ N, cov j) / (1-2*t) ∧
      -allOn p (E i) - 2*(allOn p (E i))^2 + (∑ j ∈ D, cov j) - (∑ j ∈ D, corr j) ≤
      F i.val - F (i.val+1) := by
  intro F N cov corr
  let C (R : Finset ι) := ∀ k, i < k → ¬ E k ⊆ R
  let Q (R : Finset ι) := E i ⊆ R ∧ C R
  let x := probBits p Q / probBits p C
  let a := allOn p (E i)
  have hc : 0 < probBits p C := by
    apply L30b_aux5 p hp
    intro k _ h
    obtain ⟨u,hu⟩ := hne k
    exact Finset.notMem_empty u (h hu)
  have ha : a ≤ t := by
    refine le_trans (Finset.single_le_sum (fun j _ => Finset.prod_nonneg
      (fun e _ => (hp e).1)) ?_) (ht i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h =>
      (hne i).ne_empty ((Finset.disjoint_self_iff_empty _).mp h)⟩
  have hx : 0 ≤ x := div_nonneg (L30b_aux4 p hp _) hc.le
  have hxa : x ≤ a := (div_le_iff₀ hc).mpr (L30b_aux14 p hp C
    (fun _ _ h h' j hj hu => h' j hj (hu.trans h)) _)
  have hl := L30b_aux20 x a hx hxa (ha.trans ht')
  have he : F i.val - F (i.val+1) = Real.log (1-x) := by
    have he1 : (fun R => ∀ k : Fin m, i.val ≤ k.val → ¬ E k ⊆ R) =
        (fun R => C R ∧ ¬ Q R) := by
      funext R
      apply propext
      constructor
      · intro h
        exact ⟨fun k hk => h k (Fin.lt_def.mp hk).le,fun h' => h i le_rfl h'.1⟩
      · intro h k hk
        by_cases h' : i = k
        · subst k; exact fun hu => h.2 ⟨hu,h.1⟩
        exact h.1 k (by omega)
    have he2 : (fun R => ∀ k : Fin m, i.val + 1 ≤ k.val → ¬ E k ⊆ R) = C := rfl
    have hx' : probBits p Q < probBits p C :=
      (div_lt_one hc).mp (show x < 1 by linarith only [hxa,ha,ht'])
    unfold F
    rw [he1,he2,L30b_aux7 p (Q := C) (P := Q) (fun _ h => h.2),
      ← Real.log_div (sub_pos.mpr hx').ne' hc.ne',sub_div,div_self hc.ne']
  have he' : x * probBits p C = probBits p Q := div_mul_cancel₀ _ hc.ne'
  have hu : a * probBits p C - probBits p Q ≤
      (∑ j ∈ N, cov j) / (1-2*t) * probBits p C :=
    (L30b_aux19 p hp E t ht' ht i D hD).1
  have hd : ((∑ j ∈ D, cov j) - ∑ j ∈ D, corr j) * probBits p C ≤
      a * probBits p C - probBits p Q :=
    (L30b_aux19 p hp E t ht' ht i D hD).2
  rw [he]
  change Real.log (1-x) ≤ -a + _ ∧ -a - 2*a^2 + _ - _ ≤ Real.log (1-x)
  constructor
  · refine hl.1.trans (le_of_mul_le_mul_right ?_ hc)
    linarith only [he',hu]
  · refine le_trans (le_of_mul_le_mul_right ?_ hc) hl.2
    linarith only [he',hd]
theorem L30b_aux22 {m : ℕ} (D : Finset (Fin m × Fin m)) (f : Fin m × Fin m → ℝ) :
    (∑ i, ∑ j ∈ Finset.univ with (i,j) ∈ D, f (i,j)) = ∑ ij ∈ D, f ij := by
  have h : D = (Finset.univ ×ˢ Finset.univ).filter (fun ij => ij ∈ D) := by
    ext ij; simp
  conv_rhs => rw [h]
  rw [Finset.sum_filter, Finset.sum_product]
  simp only [Finset.sum_filter]
theorem L30b_aux23 {m : ℕ} (p : ι → ℝ) (E : Fin m → Finset ι) :
    let F (l : ℕ) := Real.log (probBits p (fun R => ∀ k : Fin m, l ≤ k.val → ¬ E k ⊆ R))
    (∑ i : Fin m, (F i.val - F (i.val+1))) = Real.log (probBits p (avoids E)) := by
  intro F
  rw [Fin.sum_univ_eq_sum_range (fun i => F i - F (i+1)) m,Finset.sum_range_sub']
  have he : (fun R => ∀ k : Fin m, m ≤ k.val → ¬ E k ⊆ R) = (fun _ => True) := by
    funext R
    exact eq_true (fun k hk => (Nat.not_le.mpr k.isLt hk).elim)
  unfold F
  rw [he,L30b_aux2,Real.log_one,sub_zero]
  simp; rfl
set_option maxHeartbeats 1200000 in
theorem L30b_aux24 {m : ℕ} (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (E : Fin m → Finset ι) (hne : ∀ i, (E i).Nonempty)
    (t : ℝ) (ht' : t ≤ 1/4)
    (ht : ∀ i, (∑ j ∈ Finset.univ with ¬ Disjoint (E i) (E j), allOn p (E j)) ≤ t)
    (D : Finset (Fin m × Fin m))
    (hD : D ⊆ Finset.univ.filter (fun ij => ij.1 < ij.2 ∧ ¬ Disjoint (E ij.1) (E ij.2))) :
    let J := Finset.univ.filter (fun ij : Fin m × Fin m => ij.1 < ij.2 ∧ ¬ Disjoint (E ij.1) (E ij.2))
    let cov (ij : Fin m × Fin m) := allOn p (E ij.1 ∪ E ij.2) - allOn p (E ij.1) * allOn p (E ij.2)
    let corr (ij : Fin m × Fin m) := allOn p (E ij.1 ∪ E ij.2) * (∑ k ∈ Finset.univ with
      k ≠ ij.1 ∧ k ≠ ij.2 ∧ ¬ Disjoint (E k) (E ij.1 ∪ E ij.2),
        allOn p (E k \ (E ij.1 ∪ E ij.2)))
    let a := ∑ i, allOn p (E i)
    let sqs := ∑ i, (allOn p (E i))^2
    let L0 := Real.log (probBits p (avoids E))
    L0 ≤ -a + (∑ ij ∈ J, cov ij)/(1-2*t) ∧
      (-a) - 2*sqs + (∑ ij ∈ D, cov ij) - (∑ ij ∈ D, corr ij) ≤ L0 := by
  intro J cov corr a sqs L0
  let F (l : ℕ) := Real.log (probBits p (fun R => ∀ k : Fin m, l ≤ k.val → ¬ E k ⊆ R))
  let S (d : Finset (Fin m × Fin m)) (i : Fin m) :=
    Finset.univ.filter fun j => (i,j) ∈ d
  have h (i : Fin m) :
      F i.val - F (i.val+1) ≤ -allOn p (E i) + (∑ j ∈ S J i, cov (i,j))/(1-2*t) ∧
      -allOn p (E i) - 2*(allOn p (E i))^2 + (∑ j ∈ S D i, cov (i,j)) -
        (∑ j ∈ S D i, corr (i,j)) ≤ F i.val - F (i.val+1) := by
    have he : S J i = Finset.univ.filter (fun j => i < j ∧ ¬ Disjoint (E i) (E j)) := by
      ext j; simp [S,J]
    rw [he]
    exact L30b_aux21 p hp E hne t ht' ht i (S D i)
      (fun j hj => (Finset.mem_filter.mp (hD (Finset.mem_filter.mp hj).2)).2.1)
  have he : (∑ i : Fin m, (F i.val - F (i.val+1))) = L0 := L30b_aux23 p E
  constructor
  · have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
    rw [he,Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.sum_div] at hu
    exact hu.trans_eq (by rw [← L30b_aux22 J cov])
  · have hd := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
    rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib,← Finset.mul_sum] at hd
    rw [← L30b_aux22 D cov,← L30b_aux22 D corr]
    exact hd
theorem L30b : NoHits := by
  intro α _ p hp m E hne t _ ht' ht
  exact ⟨(L30b_aux24 p hp E hne t ht' ht ∅ (by simp)).1,
    fun D hD => (L30b_aux24 p hp E hne t ht' ht D hD).2⟩
end Avoidance
def pairs (U : Block n) := U.powersetCard 2
def inside (P : Fam n) := P.biUnion pairs
def absent (G : Graph n) (R : Block n) := (pairs R).filter (indep G)
def edgeCount (G : Graph n) : ℝ := (absent G Finset.univ).card
def component (H : Fam n) (U : Block n) : Fam n :=
  H.filter fun V => Relation.ReflTransGen
    (fun X Y => X ∈ H ∧ Y ∈ H ∧ ¬ Disjoint X Y) U V
def regular (n A : ℕ) (H : Fam n) : Prop :=
  (H.card : ℝ) ≤ 2*nu n A ∧
  (∀ U ∈ H, U.card = A ∧ (component H U).card ≤ 1100) ∧
  ∀ U ∈ H, ∀ V ∈ H, U ≠ V → (U ∩ V).card ≤ 1
def typical (n A : ℕ) (H : Fam n) : Prop :=
  regular n A H ∧ num H (fun U => 1 < (component H U).card) ≤
    nu n A * powN n (-2/1000)
def matchings (H : Fam n) (j : ℕ) := H.powerset.filter fun P => P.card = j ∧ disj P
def maxSet (H : Fam n) : Finset ℕ :=
  (Finset.range (H.card + 1)).filter fun j => (matchings H j).Nonempty
def value (A k : ℕ) (H : Fam n) (j : ℕ) : ℝ :=
  Dscore n (n-A*j) (k-j) (A-1) + Real.log (matchings H j).card
def sparseD (A k : ℕ) (H : Fam n) : ℝ :=
  if h : (maxSet H).Nonempty then (maxSet H).sup' h (value A k H) else 0
def thinT (n : ℕ) := powN n (1/4)
def PoissonLaw (n A : ℕ) : Prop :=
  ∀ H : Fam n, regular n A H →
    let m := Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A)
    |pr n (fun G => family A G = H) - m| ≤ eps n * m
variable {A b k : ℕ} {x y : ℝ}
def admissS (H P : Fam n) : Prop :=
  ∀ U ∈ P, (U ∩ unionV H).card ≤ 1100 ∧
    ∀ V ∈ H, (U ∩ unionV (component H V)).card ≤ 1
def smallY (c : ℕ) (R : Block n) (G : Graph n) : ℝ :=
  num (family c G) (fun U => U ⊆ R)
def Ipair (P Q : Fam n) : ℝ := (inside P ∩ inside Q).card
def bigJ (c : ℕ) (P Q : Fam n) : ℝ :=
  num (P ×ˢ Q) fun UV => 3*c < 4*(UV.1 ∩ UV.2).card
def cores (P Q : Fam n) : ℝ :=
  ∑ uv ∈ P ×ˢ Q, if 3*L n ≤ 2*((uv.1 ∩ uv.2).card : ℝ)
    then ((uv.1 ∩ uv.2).card : ℝ) else 0
def agreeCost (H P Q : Fam n) : ℝ :=
  1 / pwr (inside Q \ (inside P ∪ inside H)).card
def tokens (D : Finset (Fam n)) (K c : ℕ) (r : Profile)
    (ok : Fam n → Prop) : Finset (Item n) :=
  Finset.univ.filter fun i =>
    i.1 ∈ D ∧ i.2 ∈ shapes (leftV i.1) K c r ∧ ok i.2
def sparseTrial (A k : ℕ) (H : Fam n) (j : ℕ) (r : Profile) : Trial n :=
  let B := A-1
  let M := n-A*j
  let D := matchings H j
  let R := leftV H
  let N := d n
  let V := nu R.card B
  let f := edgesIn B r
  let q := (r B : ℝ)/V
  let h := 2*(q*V*d B-f)/N
  let extn := (r B : ℝ)*n/pwr B
  let lam := (r B : ℝ)^2/nu M B
  let W := fun G : Graph n => Real.exp
    (-q*(smallY B R G + A*nu n A - V) + h*(edgeCount G - N/2))
  let a := Real.exp (-f*Real.log 2 - f^2/(2*N) - lam/2 - extn)
  { C := tokens D (k-j) B r (admissS H)
    term := fun i G => if proper G i.2 ∧ W G ≤ Real.exp (powN n (249/1000)) then W G else 0
    raw := fun _ => a
    norm := D.card * multiplicity M B r * a
    near := fun i u => (1-Real.exp (-1000000))*M < cores i.2 u.2
    farCost := fun i u =>
      let I := Ipair i.2 u.2
      let J := bigJ B i.2 u.2
      Real.exp (I*Real.log 2 - f^2/N - lam + 2*f*I/N + 2*q*J + 2*J*n/pwr B)
    nearCost := fun i u => agreeCost H i.2 u.2
    loss := Real.exp (2*powN n (249/1000))
    cap := Real.exp (powN n (1/10)) }
structure ThinSetup (n A k : ℕ) (H : Fam n) (j : ℕ) (r : Profile) : Prop where
  hk : Base n k
  ht : typical n A H
  he : (fibers A H).Nonempty
  hj : j ∈ maxSet H
  high : thinT n ≤ value A k H j
  best : value A k H j = sparseD A k H
  unused : ((H.card - j : ℕ) : ℝ) ≤ 2*nu n A * powN n (-1/750)
  profile : ProfileOK n (n-A*j) (k-j) (A-1) r
variable {H : Fam n} {j : ℕ} {r : Profile}
def forcePhi (A : ℕ) (H P : Fam n) (R : Block n) (q h : ℝ) : ℝ :=
  av ((allG n).filter (fun G => proper G (H ∪ P))) fun G =>
    if family A G = H then Real.exp (-q*smallY (A-1) R G + h*(edgeCount G - d n/2)) else 0
def PlantedPhi (A : ℕ) (x : ℝ) (H : Fam n) (k j : ℕ) (r : Profile) : Prop :=
  ∀ q h : ℝ, 0 ≤ q → q ≤ (L n)^10 * powN n (-x) → |h| ≤ (L n)^10/n →
    let C := (sparseTrial A k H j r).C
    ∀ i ∈ C, ∀ Q : Fam n, (Q = ∅ ∨ ∃ u ∈ C, u.2 = Q) →
    let P := i.2
    let B := A-1
    let R := leftV H
    let V := nu R.card B
    let xi := h/2-q*V*d B/d n
    let cnt := num (P ∪ Q) (fun U => U.card = B ∧ U ⊆ R)
    let safe := num P (fun U => U.card = B) + num Q (fun U => U.card = B) - 2*bigJ B P Q
    let f := ((inside (H ∪ (P ∪ Q))).card : ℝ)
    let a := -nu n A + q*(A*nu n A-V) + xi*f + d n*xi^2/2 + q^2*V/2 -
      q*cnt - safe*n/pwr B
    let v := forcePhi A H (P ∪ Q) R q h
    v ≤ Real.exp (a + eps n/100) ∧ (Q = ∅ → Real.exp (a - eps n/100) ≤ v)
section
open Finset Real
open Finset renaming mem_filter → mf, mem_powersetCard → mc, mem_union → mu, mem_sdiff → msd, mem_inter → mi, card_le_card → clc, sum_le_sum → sls, card_powersetCard → cpc, filter_subset → fsb, mem_biUnion → mbu, sum_filter_add_sum_filter_not → sfaf, eq_of_subset_of_card_le → esc
lemma L40a_m225 {a b c:ℝ} (u:a≤ b) (v:0≤ c):a*c≤ b*c:=
 mul_le_mul_of_nonneg_right u v
lemma L40a_m226 {a b c:ℝ} (u:a≤ b) (v:0≤ c):c*a≤ c*b:=
 mul_le_mul_of_nonneg_left u v
lemma L40a_m227 {a b c:ℝ} (u:a≤ b) (v:0≤ c):a/c≤ b/c:=
 div_le_div_of_nonneg_right u v
lemma L40a_m228 {a:ℝ} {i j:ℕ} (u:1≤ a) (v:i≤ j):a^i≤ a^j:=
 pow_le_pow_right₀ u v
lemma L40a_m229:(0:ℝ)≤2:=zero_le_two
lemma L40a_m230:(1:ℝ)≤2:=one_lt_two.le
lemma L40a_m231:(0:ℝ)<2:=zero_lt_two
lemma L40a_m232:(0:ℝ)≤1:=zero_le_one
lemma L40a_m234 {w:ℝ} (h:100≤ w):1≤ w:=le_trans (by norm_num) h
lemma L40a_m235 {w:ℝ} (h:1000≤ w):16≤ w:=le_trans (by norm_num) h
lemma L40a_m236 {w:ℝ} (h:10000≤ w):1000≤ w:=le_trans (by norm_num) h
lemma L40a_m237 {a:ℕ} (h:5≤ a):1≤(a:ℝ):=
 Nat.one_le_cast.mpr (le_trans (by decide) h)
lemma L40a_m238 {a:ℕ} (h:5≤ a):4≤ a-1:=Nat.sub_le_sub_right h 1
lemma L40a_m239 {b:ℕ} (h:4≤ b):b≠2:=by omega
lemma L40a_m240 {a:ℕ} (h:5≤ a):a-1≠2:=L40a_m239 (L40a_m238 h)
lemma L40a_m241 {a:ℕ} (h:5≤ a) {w:ℝ} (h':(a:ℝ)^2≤ w):(a:ℝ)≤ w:=
 (le_self_pow₀ (L40a_m237 h) (by decide:(2:ℕ)≠0)).trans h'
lemma L40a_m242:0< log 2:=log_pos one_lt_two
lemma L40a_m243:log 2<1:=by linarith only[log_two_lt_d9]
lemma L40a_m244:1/2≤ log 2:=by linarith only[log_two_gt_d9]
lemma L40a_m247 {a k:ℕ} (h:k=a∨k=a-1):a-1≤ k∧k≤ a:=
 h.elim (fun e=>⟨(Nat.sub_le _ _).trans e.ge,e.le⟩)
  (fun e=>⟨e.ge,e.le.trans (Nat.sub_le _ _)⟩)
lemma L40a_m248 {a:ℕ} (h:5≤ a):2≤ a:=le_trans (by decide) h
lemma L40a_m249 {a:ℕ} (h:4≤ a):2≤ a:=le_trans (by decide) h
lemma L40a_m250 {w c:ℝ} {s t:ℕ} (hw:10000≤ w)
  (hc:c≤10000) (h:s+1≤ t):c*w^s≤ w^t:=by
 have ho:1≤ w:=le_trans (by norm_num) hw
 have hp:=pow_nonneg (zero_le_one.trans ho) s
 refine (mul_le_mul_of_nonneg_right (hc.trans hw) hp).trans ?_
 rw[mul_comm,←pow_succ]
 exact pow_le_pow_right₀ ho h
lemma L40a_m251 (h:1<(n:ℝ)):1/(n:ℝ)≤ powN n (-1/250):=by
 have hb:=rpow_le_rpow_of_exponent_le h.le (by norm_num:(-1:ℝ)≤-1/250)
 rwa [rpow_neg_one,←one_div] at hb
lemma L40a_m252 {a:ℕ} (h:5≤ a):1≤ a:=le_trans (by decide) h
lemma L40a_m253 {a b:ℕ} (h:a=b+1):a≠b:=ne_of_eq_of_ne h (Nat.succ_ne_self _)
lemma L40a_m211 {w:ℝ} (a:100≤ w):0< w:=lt_of_lt_of_le (by norm_num) a
lemma L40a_m212 {w:ℝ} (a:1000≤ w):0< w:=lt_of_lt_of_le (by norm_num) a
lemma L40a_m213 {w:ℝ} (a:1000≤ w):1≤ w:=le_trans (by norm_num) a
lemma L40a_m214 {w:ℝ} (a:10000≤ w):0< w:=lt_of_lt_of_le (by norm_num) a
lemma L40a_m215 {w:ℝ} (a:10000≤ w):1≤ w:=le_trans (by norm_num) a
lemma L40a_m216 {a:ℕ} (h:5≤ a):a=a-1+1:=by omega
lemma L40a_m217 {a:ℕ} (h:5≤ a):a≠a-1:=by omega
abbrev L40a_m218 (n B:ℕ) (q h:ℝ) (e:Block n):=
 if e.card=B then 1-exp (-q) else exp h/(exp h+1)
abbrev L40a_m219 (B:ℕ) (F:Fam n) (U:Block n):=
 (pairs U\F)∪(if U.card=B then {U} else ∅)
abbrev L40a_m220 (B:ℕ) (P Q:Fam n):=
 P.filter (fun U=>U.card=B∧∀W∈Q,4*(U∩W).card≤3*B)
abbrev L40a_m233 (B:ℕ) (P Q:Fam n):=
 Q.filter (fun W=>W.card=B∧∀U∈P,4*(U∩W).card≤3*B)
abbrev L40a_m221 (A:ℕ) (T F D:Fam n) (E:Block n→Fam n):=
 T.filter fun U=>(E U).Nonempty∧((pairs U∩F).card≤1∨
  (U.card=A∧∃W∈D,W⊆U∧pairs U∩F=pairs W))
abbrev L40a_m222 (A B:ℕ) (H P:Fam n) (R:Block n):=
 ((univ:Block n).powersetCard A\H)∪(R.powersetCard B\P)
abbrev L40a_m223 (A:ℕ) (R:Block n) (F:Fam n):=
 (R.powersetCard A).filter fun U=>Disjoint (pairs U) F
lemma L40a_m224 {A B:ℕ} {H P:Fam n} {R U:Block n} (h:U∈L40a_m222 A B H P R):
  U.card=A∨U.card=B:=
 (mu.mp h).imp (fun a=>(mc.mp (msd.mp a).1).2)
  (fun a=>(mc.mp (msd.mp a).1).2)
lemma L40a_m1 {α β ι:Type} (s:Finset α) (t:Finset β)
  (x:ι→α→ℝ) (y:ι→β→ℝ) (I:Finset ι)
  (w:α→ℝ) (v:β→ℝ)
  (h:∀J⊆I,(∑a∈s,w a*∏i∈J,x i a)=
   ∑b∈t,v b*∏i∈J,y i b):
  (∑a∈s,w a*∏i∈I,(1 - x i a))=
   ∑b∈t,v b*∏i∈I,(1 - y i b):=by
 induction I using Finset.induction_on generalizing w v with
 | empty=> simpa using h ∅ (Finset.empty_subset _)
 | @insert i I hi ih=>
  have h0:=ih w v (fun J hJ=> h J (by grind))
  have h1:(∑a∈s,(w a*x i a)*∏j∈I,(1 - x j a))=
    ∑b∈t,(v b*y i b)*∏j∈I,(1 - y j b):=by
   apply ih
   intro J hJ
   have hj:i∉J:=fun ht=> hi (hJ ht)
   simpa only[prod_insert hj,mul_assoc] using
    h (insert i J) (by grind)
  have splitM (r u z:ℝ):r*((1-u)*z)=r*z-r*u*z:=by ring
  simp only[prod_insert hi,splitM,sum_sub_distrib,h0,h1]
lemma L40a_m2 {α:Type} [Fintype α] (p:α→ℝ) (U:Finset α):
  (∑R:Finset α,((∏e∈R,p e)*∏e∈univ\R,(1-p e))*
   (if U⊆R then (1:ℝ) else 0))=∏e∈U,p e:=by
 let f:=fun e=> if e∈U then (0:ℝ) else 1-p e
 calc
  _=∑R:Finset α,(∏e∈R,p e)*∏e∈univ\R,f e:=by
   apply sum_congr rfl
   intro R _
   by_cases h:U⊆R
   ·rw[if_pos h,mul_one]
    congr 1
    apply prod_congr rfl
    intro e he
    exact (if_neg fun h'=>(msd.mp he).2 (h h')).symm
   ·rw[if_neg h,mul_zero]
    obtain ⟨e,he,he'⟩:∃e∈U,e∉R:=by
     rw[Finset.subset_iff] at h
     push Not at h
     exact h
    have he0:(∏e∈univ\R,f e)=0:=
     prod_eq_zero (msd.mpr ⟨mem_univ e,he'⟩) (if_pos he)
    rw[he0,mul_zero]
  _=∏e,(p e+f e):=by rw[prod_add,powerset_univ]
  _=∏e,(if e∈U then p e else 1):=by
   apply prod_congr rfl
   intro e _
   unfold f
   split<;> ring
  _=_:=by rw[←prod_filter]; simp
lemma L40a_m3 {α ι:Type} (E:ι→Finset α) (J:Finset ι)
  (R:Finset α):
  (∏i∈J,if E i⊆R then (1:ℝ) else 0)=
   if J.biUnion E⊆R then (1:ℝ) else 0:=by
 by_cases h:∀i∈J,E i⊆R
 ·rw[if_pos (biUnion_subset_iff_forall_subset.mpr h)]
  exact prod_eq_one fun i hi=> if_pos (h i hi)
 rw[if_neg (fun hh:J.biUnion E⊆R=> h (biUnion_subset_iff_forall_subset.mp hh))]
 push Not at h
 obtain ⟨i,hi,h⟩:=h
 exact prod_eq_zero hi (if_neg h)
lemma L40a_m4 {α ι:Type} [Fintype α] (p:α→ℝ)
  (hp:∀e,0≤ p e∧p e<1) (E:ι→Finset α) (I:Finset ι)
  (U:Finset α):
  let w:=fun R:Finset α=>(∏e∈R,p e)*∏e∈univ\R,(1-p e)
  let g:=fun R=>∏i∈I,(1 - if E i⊆R then (1:ℝ) else 0)
  (∑R,w R*(if U⊆R then (1:ℝ) else 0)*g R)≤
   (∏e∈U,p e)*(∑R,w R*g R):=by
 intro w g
 let y:=fun i R=> if E i⊆R then (1:ℝ) else 0
 let q:=∏e∈U,p e
 have hp0:0≤ q:=prod_nonneg fun i _=>(hp i).1
 have hw (R:Finset α):0≤ w R:=
  mul_nonneg (prod_nonneg fun i _=>(hp i).1)
   (prod_nonneg fun i _=> sub_nonneg.mpr (hp i).2.le)
 have hm (J:Finset ι) (_:J⊆I):
   (∑R,(w R*(if U⊆R then (1:ℝ) else 0))*∏i∈J,y i R)=
   ∑R,(q*w R)*∏i∈J,y i (R∪U):=by
  let A:=J.biUnion E
  have h1 (R:Finset α):
    (w R*(if U⊆R then (1:ℝ) else 0))*(∏i∈J,y i R)=
     w R*(if U∪A⊆R then (1:ℝ) else 0):=by
   unfold y A
   simp only[L40a_m3,union_subset_iff]
   split_ifs<;> simp only[mul_one,mul_zero]<;> grind
  have h₂ (R:Finset α):
    q*w R*(∏i∈J,y i (R∪U))=
     q*(w R*(if A\U⊆R then (1:ℝ) else 0)):=by
   have hf:A⊆R∪U↔A\U⊆R:=by
    simp only[Finset.subset_iff,mu,msd]
    grind
   unfold y
   rw[L40a_m3,mul_assoc]
   change q*(w R*(if A⊆R∪U then (1:ℝ) else 0))=_
   simp only[hf]
  simp only[h1,h₂,←mul_sum]
  change (∑R:Finset α,w R*(if U∪A⊆R then (1:ℝ) else 0))=
   q*(∑R:Finset α,w R*(if A\U⊆R then (1:ℝ) else 0))
  unfold w q
  rw[L40a_m2,L40a_m2,←prod_union disjoint_sdiff,
   union_sdiff_self_eq_union]
 have h:=L40a_m1 univ univ y (fun i R=> y i (R∪U)) I
  (fun R=> w R*(if U⊆R then (1:ℝ) else 0)) (fun R=> q*w R) hm
 change (∑R,w R*(if U⊆R then (1:ℝ) else 0)*g R)=
  ∑R,q*w R*g (R∪U) at h
 rw[h,mul_sum]
 apply sls
 intro R _
 rw[mul_assoc]
 apply L40a_m226 _ hp0
 apply L40a_m226 _ (hw R)
 apply Finset.prod_le_prod
 ·intro i _
  split<;> norm_num
 intro i _
 by_cases hi:E i⊆R
 ·rw[if_pos hi,if_pos (show E i⊆R∪U by grind)]
 rw[if_neg hi]
 split<;> norm_num
lemma L40a_m5 {α ι:Type} [Fintype α] (p:α→ℝ)
  (hp:∀e,0≤ p e∧p e<1) (E:ι→Finset α) (I D:Finset ι)
  (hd:Disjoint I D):
  let w:=fun R:Finset α=>(∏e∈R,p e)*∏e∈univ\R,(1-p e)
  let g:=fun (J:Finset ι) R=>∏i∈J,(1 - if E i⊆R then (1:ℝ) else 0)
  let C:=∑R,w R*g I R
  let U:=∑i∈D,∏e∈E i,p e
  C - U*C≤∑R,w R*g (I∪D) R:=by
 intro w g C U
 let y:=fun i R=> if E i⊆R then (1:ℝ) else 0
 have hw (R:Finset α):0≤ w R:=
  mul_nonneg (prod_nonneg fun i _=>(hp i).1)
   (prod_nonneg fun i _=> sub_nonneg.mpr (hp i).2.le)
 have hg (J:Finset ι) (R:Finset α):0≤ g J R:=by
  apply prod_nonneg
  intro i _
  split<;> norm_num
 have hb (R:Finset α):1 - (∑i∈D,y i R)≤ g D R:=by
  by_cases h:∀i∈D,¬E i⊆R
  ·have h0:(∑i∈D,y i R)=0:=sum_eq_zero fun i hi=> if_neg (h i hi)
   have h1:g D R=1:=prod_eq_one fun i hi=> by simp[h i hi]
   rw[h0,h1]
   norm_num
  push Not at h
  obtain ⟨i,hi,h⟩:=h
  have ht:y i R≤∑j∈D,y j R:=by
   apply single_le_sum _ hi
   intro j _
   unfold y
   split<;> norm_num
  have hy:y i R=1:=if_pos h
  linarith only[ht,hy,hg D R]
 have hk:(∑i∈D,∑R,(w R*y i R)*g I R)≤U*C:=by
  unfold U
  rw[sum_mul]
  apply sls
  intro i _
  exact L40a_m4 p hp E I (E i)
 rw[sum_comm] at hk
 refine (sub_le_sub_left hk C).trans ?_
 unfold C
 rw[←sum_sub_distrib]
 apply sls
 intro R _
 have h:g (I∪D) R=g I R*g D R:=prod_union hd
 rw[h,←sum_mul,←mul_sum]
 have ht:=L40a_m226 (hb R) (mul_nonneg (hw R) (hg I R))
 linarith only[ht]
lemma L40a_m6 {Ω α ι:Type} [Fintype α] (p:α→ℝ)
  (hp:∀e,0≤ p e∧p e<1) (E:ι→Finset α)
  (I D:Finset ι) (hd:Disjoint I D)
  (s:Finset Ω) (w:Ω→ℝ) (x:ι→Ω→ℝ) (Z:ℝ) (hZ:0≤Z)
  (hm:∀J⊆I∪D,(∑a∈s,w a*∏i∈J,x i a)=
   Z*∏e∈J.biUnion E,p e):
  let g:=fun R=>∏i∈I,(1 - if E i⊆R then (1:ℝ) else 0)
  let C:=∑R:Finset α,((∏e∈R,p e)*∏e∈univ\R,(1-p e))*g R
  let U:=∑i∈D,∏e∈E i,p e
  let v:=∑a∈s,w a*∏i∈I∪D,(1 - x i a)
  Z*(C - U*C)≤ v∧v≤Z*C:=by
 intro g C U v
 let b:=fun R:Finset α=>(∏e∈R,p e)*∏e∈univ\R,(1-p e)
 let y:=fun i R=> if E i⊆R then (1:ℝ) else 0
 have hv:v=∑R,(Z*b R)*∏i∈I∪D,(1 - y i R):=by
  apply L40a_m1
  intro J hJ
  rw[hm J hJ]
  unfold y b
  simp only[L40a_m3,mul_assoc Z,←mul_sum,L40a_m2]
 rw[hv]
 simp only[mul_assoc Z,←mul_sum]
 constructor
 ·exact L40a_m226 (L40a_m5 p hp E I D hd) hZ
 apply L40a_m226 _ hZ
 apply sls
 intro R _
 have hb:0≤ b R:=
  mul_nonneg (prod_nonneg fun i _=>(hp i).1)
   (prod_nonneg fun i _=> sub_nonneg.mpr (hp i).2.le)
 apply L40a_m226 _ hb
 rw[prod_union hd]
 apply mul_le_of_le_one_right
 ·apply prod_nonneg
  intro i _
  unfold y
  split<;> norm_num
 apply prod_le_one<;> intro i _<;> unfold y<;> split<;> norm_num
lemma L40a_m7 {α ι:Type} [Fintype α] (p:α→ℝ)
  (F:ι→Finset α) {m:ℕ} (z:Fin m→ι) (hz:Function.Injective z):
  (∑R:Finset α,((∏e∈R,p e)*∏e∈univ\R,(1-p e))*
   ∏i∈univ.image z,(1 - if F i⊆R then (1:ℝ) else 0))=
   probBits p (avoids (fun i=>F (z i))):=by
 unfold probBits allOn
 rw[sum_filter]
 apply sum_congr rfl
 intro R _
 rw[prod_image hz.injOn]
 unfold avoids
 by_cases h:∀i,¬F (z i)⊆R
 ·simp[h]
 rw[if_neg h]
 push Not at h
 obtain ⟨i,hi⟩:=h
 rw[prod_eq_zero (mem_univ i) (by simp[hi]),mul_zero]
lemma L40a_m8 {α:Type} [Fintype α] (p:α→ℝ)
  (hp:∀e,0≤ p e∧p e<1)
  {m:ℕ} (E:Fin m→Finset α) (hE:∀i,(E i).Nonempty):
  0< probBits p (avoids E):=by
 apply sum_pos'
 ·intro R _
  exact mul_nonneg (prod_nonneg fun i _=>(hp i).1)
   (prod_nonneg fun i _=> sub_nonneg.mpr (hp i).2.le)
 refine ⟨∅,mf.mpr ⟨mem_univ _,?_⟩,?_⟩
 ·intro i hi
  obtain ⟨e,he⟩:=hE i
  exact Finset.notMem_empty e (hi he)
 ·unfold allOn
  rw[prod_empty,one_mul]
  exact prod_pos fun i _=> sub_pos.mpr (hp i).2
lemma L40a_m9 (C u l a b:ℝ) (hc:0<C) (hu:0≤ u) (hu':u≤1/2)
  (ha:a≤ l+log C - 2*u) (hb:exp l*(C - u*C)≤ b):
  exp a≤ b:=by
 have h:exp (-(2*u))≤1-u:=by
  rw[exp_neg,←one_div]
  apply (div_le_iff₀ (exp_pos _)).mpr
  refine le_trans ?_ (L40a_m226 (add_one_le_exp (2*u))
   (by linarith:0≤1-u))
  nlinarith
 refine (exp_le_exp.mpr ha).trans (le_trans ?_ hb)
 rw[show l+log C - 2*u=l+(log C+-(2*u)) by ring,
  exp_add,exp_add,exp_log hc]
 apply L40a_m226 _ (exp_pos _).le
 linarith only[L40a_m226 h hc.le]
lemma L40a_m10 (μ M V N d f q h c b:ℝ) (hN:0<N):
  let ξ:=h/2-q*V*d/N
  (h*f/2+N*h^2/8 - q*c) -
    (μ+q*V - q^2*V/2+q*V*d*(h/2+f/N)+b)+
    (q*M*μ+(q*V*d)^2/(2*N))=
   -μ+q*(M*μ-V)+ξ*f+N*ξ^2/2+q^2*V/2 - q*c - b:=by
 dsimp only
 field_simp
 ring
lemma L40a_m11 (l l₀ S S0 D D' D0 t s c u e X:ℝ)
  (he:0≤ e) (hl:-e≤ l-l₀∧l-l₀≤ e)
  (hS:-e≤S-S0∧S-S0≤ e)
  (hD:D-D0≤ e) (hD':-e≤D'-D0)
  (ht:t≤1/4) (hsmall:t*D≤ e)
  (hs:s≤ e) (hc:c≤ e) (hu:u≤ e)
  (hx:X≤-S+D/(1-2*t)) (hy:-S-2*s+D'-c≤X):
  l+X≤ l₀-S0+D0+8*e∧
  l₀-S0+D0-8*e≤ l+X - 2*u:=by
 have hd:D/(1-2*t)≤D+4*e:=by
  have ht':0<1-2*t:=by linarith
  field_simp
  nlinarith only[hsmall,show 0≤ e*(1/4-t) by
   have:0≤1/4-t:=by linarith
   positivity]
 constructor<;> linarith
lemma L40a_m12 (avd:NoHits) {Ω α ι:Type} [Fintype α] [da:DecidableEq α] [di:DecidableEq ι]
  (p:α→ℝ) (hp:∀e,0≤ p e∧p e<1)
  (F:ι→Finset α) {m:ℕ} (z:Fin m→ι) (hz:Function.Injective z)
  (O:Finset ι) (ho:Disjoint (univ.image z) O)
  (s:Finset Ω) (w:Ω→ℝ) (x:ι→Ω→ℝ)
  (t l l₀ S0 D0 δ:ℝ) (b:Prop)
  (hm:∀J⊆univ.image z∪O,(∑a∈s,w a*∏i∈J,x i a)=
   exp l*∏e∈J.biUnion F,p e)
  (ht:0≤ t) (ht':t≤1/4) (he:0≤δ) (he':δ≤1/2)
  (hl:|l-l₀|≤δ) (hu:b→(∑i∈O,∏e∈F i,p e)≤δ):
  let E:=fun i=>F (z i)
  let J:=(univ:Finset (Fin m×Fin m)).filter
   fun ij=> ij.1< ij.2∧¬Disjoint (E ij.1) (E ij.2)
  let cov:=fun ij:Fin m×Fin m=>
   allOn p (E ij.1∪E ij.2) - allOn p (E ij.1)*allOn p (E ij.2)
  let a:=∑i,allOn p (E i)
  let sqs:=∑i,(allOn p (E i))^2
  let v:=∑a∈s,w a*∏i∈univ.image z∪O,(1 - x i a)
  (∀i,(E i).Nonempty)→
  (∀i,(∑j∈univ with ¬Disjoint (E i) (E j),allOn p (E j))≤ t)→
  |a-S0|≤δ→ sqs≤δ→
  (∑ij∈J,cov ij)-D0≤δ→ t*(∑ij∈J,cov ij)≤δ→
  ∀D⊆J,
   let corr:=∑ij∈D,
    let U:=E ij.1∪E ij.2
    allOn p U*(∑k∈univ with k≠ij.1∧k≠ij.2∧¬Disjoint (E k) U,
     allOn p (E k\U))
   (-δ)≤(∑ij∈D,cov ij)-D0→ corr≤δ→
   v≤ exp (l₀-S0+D0+8*δ)∧(b→ exp (l₀-S0+D0-8*δ)≤ v):=by
 have dea:da=(fun a b=> propDecidable (a=b)):=Subsingleton.elim _ _
 have dei:di=(fun a b=> propDecidable (a=b)):=Subsingleton.elim _ _
 subst da
 subst di
 intro E J cov a sqs v hE hm' hS hs hD hsmall D hd corr hD' hc
 have hk:=L40a_m6 p hp F _ _ ho s w x (exp l) (exp_pos l).le hm
 dsimp only at hk
 rw[L40a_m7 p F z hz] at hk
 have hn:=avd α p hp m E hE t ht ht' hm'
 have hr:=L40a_m11 l l₀ a S0 (∑ij∈J,cov ij) (∑ij∈D,cov ij) D0 t
  sqs corr δ δ (log (probBits p (avoids E))) he (abs_le.mp hl) (abs_le.mp hS)
  hD hD' ht' hsmall hs hc le_rfl hn.1 (hn.2 D hd)
 have hpC:=L40a_m8 p hp E hE
 constructor
 ·refine hk.2.trans ?_
  have ht0:=exp_le_exp.mpr hr.1
  rw[exp_add l,exp_log hpC] at ht0
  exact ht0
 intro hb
 apply L40a_m9 _ δ l _ _ hpC he he' hr.2
 refine le_trans ?_ hk.1
 apply L40a_m226 _ (exp_pos _).le
 exact sub_le_sub_left (L40a_m225 (hu hb) hpC.le) _
lemma L40a_m14 {z:ℝ} (hz:10^60≤ log z) (hp:1< z):
  (log z/log 2)^10000000≤ z^(1/1000000:ℝ):=by
 have hp0:0< z:=by linarith
 have hz0:=log_pos hp
 have h2:=L40a_m244
 have h2':0< log 2:=by linarith
 let l:=log z/log 2
 have hl:0< l:=div_pos hz0 h2'
 have hle:l≤2*log z:=by
  apply (div_le_iff₀ h2').mpr
  linarith only[L40a_m226 h2 hz0.le]
 have ht:=log_le_sub_one_of_pos (div_pos hl (by positivity:(0:ℝ)<10^20))
 rw[log_div hl.ne' (by positivity:(10:ℝ)^20≠0),log_pow] at ht
 have hbound:(10000000:ℝ)*log l≤ log z*(1/1000000):=by
  have hb:=log_le_sub_one_of_pos (show (0:ℝ)<10 by positivity)
  norm_num at ht
  linarith only[hb,ht,hle,hz]
 rw[rpow_def_of_pos hp0,←log_le_iff_le_exp (pow_pos hl _),log_pow]
 exact_mod_cast hbound
lemma L40a_m16 (G:Graph n) (a b:Fin n) (h:a≠b):
  {a,b}∈absent G univ↔¬G.Adj a b:=by
 rw[absent,mf,pairs,mc]
 refine ⟨fun h'=> h'.2 a (by simp) b (by simp),?_⟩
 intro h'
 refine ⟨⟨subset_univ _,card_pair h⟩,?_⟩
 intro u hu v hv
 simp only[Finset.mem_insert,Finset.mem_singleton] at hu hv
 rcases hu with rfl | rfl<;> rcases hv with rfl | rfl
 ·exact G.irrefl
 ·exact h'
 ·exact fun hba=> h' hba.symm
 ·exact G.irrefl
lemma L40a_m17 (G:Graph n) (U:Block n):
  indep G U↔pairs U⊆absent G univ:=by
 constructor
 ·intro h V hv
  have hV:=mc.mp hv
  exact mf.mpr ⟨mc.mpr
   ⟨subset_univ _,hV.2⟩,fun a ha b hb=> h a (hV.1 ha) b (hV.1 hb)⟩
 intro h a ha b hb hab
 have hu:({a,b}:Block n)⊆U:=
  insert_subset ha (singleton_subset_iff.mpr hb)
 exact (L40a_m16 G a b hab.ne).mp
  (h (mc.mpr ⟨hu,card_pair hab.ne⟩)) hab
lemma L40a_m18 (G:Graph n) (P:Fam n):
  proper G P↔inside P⊆absent G univ:=by
 simp only[proper,inside,biUnion_subset_iff_forall_subset,L40a_m17]
lemma L40a_m19 (F:Fam n) (hF:F⊆pairs univ):
  ∃! G:Graph n,absent G univ=F:=by
 let G:Graph n:={
  Adj:=fun a b=> a≠b∧({a,b}:Block n)∉F
  symm:=by
   constructor
   intro a b hab
   have he:({a,b}:Block n)={b,a}:=by ext i; simp[or_comm]
   exact ⟨hab.1.symm,fun h=> hab.2 (he.symm ▸ h)⟩
  loopless:=by
   constructor
   intro a ha
   exact ha.1 rfl }
 have he (a b:Fin n) (h:a≠b):
   {a,b}∈absent G univ↔({a,b}:Block n)∈F:=by
  rw[L40a_m16 G a b h]
  change ¬(a≠b∧({a,b}:Block n)∉F)↔_
  simp[h]
 refine ⟨G,?_,?_⟩
 ·ext U
  by_cases hu:U.card=2
  ·obtain ⟨a,b,h,rfl⟩:=card_eq_two.mp hu
   exact he a b h
  constructor
  ·intro h
   exact (hu (mc.mp (mf.mp h).1).2).elim
  ·intro h
   exact (hu (mc.mp (hF h)).2).elim
 intro K hK
 apply SimpleGraph.ext
 funext a b
 apply propext
 by_cases h:a=b
 ·subst b
  simp
 have h1:=L40a_m16 K a b h
 rw[hK] at h1
 have h₂:=he a b h
 rw[L40a_m16 G a b h] at h₂
 tauto
lemma L40a_m20 (F:Fam n) (hF:F⊆pairs univ) (t:ℝ):
  (∑G∈allG n with F⊆absent G univ,t^(absent G univ).card)=
   t^F.card*(t+1)^(pairs univ\F).card:=by
 let D:=pairs (univ:Block n)\F
 let s:=(allG n).filter (fun G=>F⊆absent G univ)
 have hs (G:Graph n) (hG:G∈s):F⊆absent G univ:=
  (mf.mp hG).2
 have ha (G:Graph n):absent G univ⊆pairs univ:=
  fsb _ _
 have hsum:(∑R∈D.powerset,t^R.card)=(t+1)^D.card:=by
  simpa using
   (prod_add (fun _=> t) (fun _=>(1:ℝ)) D).symm
 change (∑G∈s,t^(absent G univ).card)=t^F.card*(t+1)^D.card
 rw[←hsum,mul_sum]
 apply sum_bij (fun G _=> absent G univ\F)
 ·intro G hG
  exact mem_powerset.mpr (sdiff_subset_sdiff_left F (ha G))
 ·intro G hG K hK he
  have he':absent K univ=absent G univ:=by
   calc
    _=(absent K univ\F)∪F:=(sdiff_union_of_subset (hs K hK)).symm
    _=_:=by rw[←he,sdiff_union_of_subset (hs G hG)]
  obtain ⟨Y,hY,hu⟩:=L40a_m19 _ (ha G)
  exact (hu G rfl).trans (hu K he').symm
 ·intro R hR
  have h:=mem_powerset.mp hR
  have hf:F∪R⊆pairs univ:=
   union_subset hF (h.trans sdiff_subset)
  obtain ⟨G,hG,_⟩:=L40a_m19 _ hf
  refine ⟨G,mf.mpr ⟨mem_univ _,by
   rw[hG]; exact subset_union_left⟩,?_⟩
  rw[hG]
  ext e
  have hx:e∈R→ e∉F:=fun h'=>(msd.mp (h h')).2
  simp only[msd,mu]
  tauto
 ·intro G hG
  rw[←pow_add,card_sdiff_of_subset (hs G hG),
   Nat.add_sub_of_le (clc (hs G hG))]
lemma L40a_m21 {α:Type} [DecidableEq α] (A F U:Finset α)
  (hf:F⊆A) (hu:U⊆A\F) (t:ℝ) (ht:0< t):
  t^(F∪U).card*(t+1)^(A\(F∪U)).card=
   t^F.card*(t+1)^(A\F).card*(t/(t+1))^U.card:=by
 have hd:Disjoint F U:=Finset.disjoint_left.mpr
  (fun _ hx hy=>(msd.mp (hu hy)).2 hx)
 have hc:(A\F).card=(A\(F∪U)).card+U.card:=by
  have h1:=clc hu
  have h₂:=union_subset hf (hu.trans sdiff_subset)
  rw[card_sdiff_of_subset h₂,card_union_of_disjoint hd]
  rw[card_sdiff_of_subset hf] at h1 ⊢
  omega
 rw[card_union_of_disjoint hd,hc,pow_add,pow_add,div_pow]
 field_simp
lemma L40a_m22 (P:Fam n):inside P⊆pairs univ:=by
 intro e he
 obtain ⟨U,_,hu⟩:=mbu.mp he
 exact mc.mpr ⟨subset_univ _,(mc.mp hu).2⟩
lemma L40a_m23 (P U:Fam n) (h c:ℝ) (hu:U⊆pairs univ\inside P):
  let F:=inside P
  let s:=(allG n).filter (fun G=> proper G P)
  let t:=exp h
  let l:=c+h*(F.card - d n/2)+
   (d n - F.card)*log ((t+1)/2)
  (∑G∈s,(exp (c+h*(edgeCount G - d n/2))/s.card)*
   (if U⊆absent G univ then (1:ℝ) else 0))=
   exp l*(t/(t+1))^U.card:=by
 intro F s t l
 let A:=pairs (univ:Block n)
 have ht:0< t:=exp_pos _
 have hf:F⊆A:=L40a_m22 P
 have hs:s=(allG n).filter (fun G=>F⊆absent G univ):=by
  ext G
  simp only[s,mf,L40a_m18,F]
 have hc:(s.card:ℝ)=2^(A\F).card:=by
  rw[hs]
  simpa [A,show (1:ℝ)+1=2 by norm_num] using L40a_m20 F hf 1
 have hsf:(s.filter (fun G=>U⊆absent G univ))=
   (allG n).filter (fun G=>F∪U⊆absent G univ):=by
  rw[hs]
  ext G
  simp only[mf,union_subset_iff,and_assoc]
 have hA:((A\F).card:ℝ)=d n - F.card:=by
  rw[card_sdiff_of_subset hf,Nat.cast_sub (clc hf)]
  simp[A,pairs,cpc,d]
 have hsum:(∑G∈s,(exp (c+h*(edgeCount G - d n/2))/s.card)*
    (if U⊆absent G univ then (1:ℝ) else 0))=
   (exp (c - h*(d n/2))/s.card)*
    (∑G∈allG n with F∪U⊆absent G univ,t^(absent G univ).card):=by
  rw[←hsf,mul_sum,sum_filter (s:=s)]
  apply sum_congr rfl
  intro G _
  split
  ·rw[mul_one,show c+h*(edgeCount G - d n/2)=
     c - h*(d n/2)+(absent G univ).card*h by unfold edgeCount; ring,
    exp_add,exp_nat_mul,div_mul_eq_mul_div]
  ·rw[mul_zero]
 rw[hsum,L40a_m20 _ (union_subset hf (hu.trans sdiff_subset)),
  L40a_m21 A F U hf hu t ht,hc]
 have hl:exp l=exp (c - h*(d n/2))*t^F.card*
   ((t+1)/2)^(A\F).card:=by
  have hh:l=c - h*(d n/2)+F.card*h+
    ((A\F).card:ℝ)*log ((t+1)/2):=by
   rw[hA]
   unfold l
   ring
  rw[hh,exp_add,exp_add,exp_nat_mul,exp_nat_mul,
   exp_log (by positivity:0<(t+1)/2)]
 simp only[hl,div_pow]
 ring
lemma L40a_m24 (P J:Fam n) (B:ℕ) (hb:B≠2) (β t:ℝ):
  let E:=fun U:Block n=>(pairs U\inside P)∪
   (if U.card=B then {U} else ∅)
  let p:=fun e:Block n=> if e.card=B then β else t
  (∏e∈J.biUnion E,p e)=
   t^(inside J\inside P).card*β^(J.filter (fun U=>U.card=B)).card:=by
 intro E p
 let X:=inside J\inside P
 let Y:=J.filter (fun U=>U.card=B)
 have hx (e:Block n) (he:e∈X):e.card≠B:=by
  have h₂:=(mc.mp (L40a_m22 J (msd.mp he).1)).2
  exact fun h=> hb (h.symm.trans h₂)
 have he:J.biUnion E=X∪Y:=by
  ext e
  simp only[mbu,E,mu,msd,
   X,Y,inside,mf]
  constructor
  ·rintro ⟨U,hU,h | h⟩
   ·exact Or.inl ⟨⟨U,hU,h.1⟩,h.2⟩
   split at h
   ·have:=Finset.mem_singleton.mp h
    subst e
    exact Or.inr ⟨hU,by assumption⟩
   exact (Finset.notMem_empty e h).elim
  ·rintro (⟨⟨U,hU,h⟩,hn⟩ | ⟨hU,h⟩)
   ·exact ⟨U,hU,Or.inl ⟨h,hn⟩⟩
   exact ⟨e,hU,Or.inr (by simp[h])⟩
 have hd:Disjoint X Y:=
  Finset.disjoint_left.mpr fun e he h=> hx e he (mf.mp h).2
 rw[he,prod_union hd]
 have h1:(∏e∈X,p e)=∏_e∈X,t:=
  prod_congr rfl fun e he=> if_neg (hx e he)
 have h₂:(∏e∈Y,p e)=∏_e∈Y,β:=
  prod_congr rfl fun e he=> if_pos (mf.mp he).2
 rw[h1,h₂,prod_const,prod_const]
lemma L40a_m25 (B:ℕ) (J:Fam n) (G:Graph n) (β:ℝ):
  let x:=fun U:Block n=>(if U.card=B then β else 1)*
   (if indep G U then (1:ℝ) else 0)
  (∏U∈J,x U)=β^(J.filter (fun U=>U.card=B)).card*
   (if proper G J then (1:ℝ) else 0):=by
 intro x
 unfold x
 rw[prod_mul_distrib,←prod_filter,prod_const]
 by_cases h:proper G J
 ·rw[if_pos h,prod_eq_one (fun U hU=> if_pos (h U hU))]
 rw[if_neg h]
 unfold proper at h
 push Not at h
 obtain ⟨U,hU,h⟩:=h
 rw[prod_eq_zero hU (if_neg h)]
lemma L40a_m26 (P J:Fam n) (B:ℕ) (hb:B≠2) (β h c:ℝ):
  let F:=inside P
  let s:=(allG n).filter (fun G=> proper G P)
  let t:=exp h
  let l:=c+h*(F.card - d n/2)+
   (d n - F.card)*log ((t+1)/2)
  let E:=L40a_m219 B F
  let p:=fun e:Block n=> if e.card=B then β else t/(t+1)
  let x:=fun (U:Block n) (G:Graph n)=>
   (if U.card=B then β else 1)*(if indep G U then (1:ℝ) else 0)
  let w:=fun G:Graph n=> exp (c+h*(edgeCount G - d n/2))/s.card
  (∑G∈s,w G*∏U∈J,x U G)=exp l*∏e∈J.biUnion E,p e:=by
 intro F s t l E p x w
 let X:=inside J\F
 let z:=β^(J.filter (fun U=>U.card=B)).card
 have he (G:Graph n) (hG:G∈s):
   proper G J↔X⊆absent G univ:=by
  have hf:F⊆absent G univ:=(L40a_m18 G P).mp (mf.mp hG).2
  rw[L40a_m18]
  constructor
  ·exact fun ht=> sdiff_subset.trans ht
  intro ht e h'
  by_cases hh:e∈F
  ·exact hf hh
  exact ht (msd.mpr ⟨h',hh⟩)
 have hX:X⊆pairs univ\inside P:=
  sdiff_subset_sdiff_left _ (L40a_m22 J)
 calc
  _=(∑G∈s,w G*(if X⊆absent G univ then (1:ℝ) else 0))*z:=by
   rw[sum_mul]
   apply sum_congr rfl
   intro G hG
   have hy:(∏U∈J,x U G)=
     z*(if proper G J then (1:ℝ) else 0):=L40a_m25 B J G β
   simp only[hy,he G hG]
   ring
  _=exp l*(t/(t+1))^X.card*z:=
   congrArg (fun a=> a*z) (L40a_m23 P X h c hX)
  _=_:=by
   have hy:(∏e∈J.biUnion E,p e)=(t/(t+1))^X.card*z:=
    L40a_m24 P J B hb β (t/(t+1))
   rw[hy,mul_assoc]
lemma L40a_m27 (H:Fam n) (A B:ℕ) (hAB:A≠B) (hH:∀U∈H,U.card=A)
  (G:Graph n) (hg:proper G H) (β:ℝ):
  let X:=(univ:Block n).powersetCard A\H
  let x:=fun U:Block n=>(if U.card=B then β else 1)*
   (if indep G U then (1:ℝ) else 0)
  (∏U∈X,(1-x U))=if family A G=H then (1:ℝ) else 0:=by
 intro X x
 by_cases h:family A G=H
 ·rw[if_pos h]
  apply prod_eq_one
  intro U hU
  obtain ⟨hc,hn⟩:=msd.mp hU
  have hu:¬indep G U:=by
   intro hu
   apply hn
   rw[←h]
   exact mf.mpr ⟨mem_univ _,(mc.mp hc).2,hu⟩
  simp[x,hu]
 rw[if_neg h]
 have hex:∃U∈X,indep G U:=by
  by_contra he
  apply h
  ext U
  constructor
  ·intro hU
   have ht:=(mf.mp hU).2
   by_contra hn
   exact he ⟨U,msd.mpr ⟨mc.mpr
    ⟨subset_univ _,ht.1⟩,hn⟩,ht.2⟩
  intro hU
  exact mf.mpr ⟨mem_univ _,hH U hU,hg U hU⟩
 obtain ⟨U,hU,hi⟩:=hex
 apply prod_eq_zero hU
 have ha:U.card=A:=(mc.mp (msd.mp hU).1).2
 simp[x,ha,hAB,hi]
lemma L40a_m28 (P:Fam n) (R:Block n) (B:ℕ) (G:Graph n) (hg:proper G P):
  smallY B R G=num P (fun U=>U.card=B∧U⊆R)+
   num (R.powersetCard B\P) (indep G):=by
 let X:=P.filter (fun U=>U.card=B∧U⊆R)
 let Y:=(R.powersetCard B\P).filter (indep G)
 have he:(family B G).filter (fun U=>U⊆R)=X∪Y:=by
  ext U
  simp only[family,mf,mem_univ,X,Y,mu,
   msd,mc]
  have ht:U∈P→ indep G U:=hg U
  tauto
 have hd:Disjoint X Y:=Finset.disjoint_left.mpr fun _ hx hy=>
  (msd.mp (mf.mp hy).1).2 (mf.mp hx).1
 have hn (S:Fam n) (p:Block n→Prop) [dp:DecidablePred p]:
   num S p=((S.filter p).card:ℝ):=by
  have hd':dp=(fun i=> propDecidable (p i)):=Subsingleton.elim _ _
  subst dp
  rfl
 unfold smallY
 rw[hn (family B G) (fun U=>U⊆R),hn P (fun U=>U.card=B∧U⊆R),
  hn _ (indep G),he,card_union_of_disjoint hd,Nat.cast_add]
lemma L40a_m29 (P:Fam n) (R:Block n) (B:ℕ) (G:Graph n) (q:ℝ):
  let Y:=R.powersetCard B\P
  let x:=fun U:Block n=>(if U.card=B then 1-exp (-q) else 1)*
   (if indep G U then (1:ℝ) else 0)
  (∏U∈Y,(1-x U))=exp (-q*num Y (indep G)):=by
 intro Y x
 rw[L7,mul_sum,exp_sum]
 apply prod_congr rfl
 intro U hU
 have hb:=(mc.mp (msd.mp hU).1).2
 by_cases hi:indep G U<;> simp[x,hb,hi]
lemma L40a_m30 (H P:Fam n) (A B:ℕ) (hAB:A≠B)
  (hH:∀U∈H,U.card=A) (R:Block n) (q h:ℝ):
  let s:=(allG n).filter (fun G=> proper G (H∪P))
  let c:=num P (fun U=>U.card=B∧U⊆R)
  let X:=(univ:Block n).powersetCard A\H
  let Y:=R.powersetCard B\P
  let x:=fun (U:Block n) (G:Graph n)=>
   (if U.card=B then 1-exp (-q) else 1)*
    (if indep G U then (1:ℝ) else 0)
  let w:=fun G:Graph n=> exp (-q*c+h*(edgeCount G - d n/2))/s.card
  (∑G∈s,w G*∏U∈X∪Y,(1-x U G))=
   av s (fun G=> if family A G=H then
    exp (-q*smallY B R G+h*(edgeCount G - d n/2)) else 0):=by
 intro s c X Y x w
 have hd:Disjoint X Y:=by
  apply Finset.disjoint_left.mpr
  intro U h1 h₂
  exact hAB ((mc.mp (msd.mp h1).1).2.symm.trans
   (mc.mp (msd.mp h₂).1).2)
 unfold av
 rw[sum_div]
 apply sum_congr rfl
 intro G hG
 have hg:=(mf.mp hG).2
 have hgH:proper G H:=fun U hU=> hg U (mu.mpr (Or.inl hU))
 have hgP:proper G P:=fun U hU=> hg U (mu.mpr (Or.inr hU))
 have ha:(∏U∈X,(1-x U G))=
   if family A G=H then (1:ℝ) else 0:=
  L40a_m27 H A B hAB hH G hgH (1-exp (-q))
 have hb:(∏U∈Y,(1-x U G))=exp (-q*num Y (indep G)):=
  L40a_m29 P R B G q
 rw[prod_union hd,ha,hb]
 by_cases hi:family A G=H
 ·have hy:smallY B R G=c+num Y (indep G):=L40a_m28 P R B G hgP
  unfold w
  simp only[if_pos hi,one_mul,hy,div_mul_eq_mul_div,←exp_add]
  congr 2
  ring
 simp[hi]
lemma L40a_m31 (q h:ℝ) (hq:0≤ q) (B:ℕ) (e:Block n):
  let t:=exp h
  let p:=if e.card=B then 1-exp (-q) else t/(t+1)
  0≤ p∧p<1:=by
 intro t p
 have ht:0< t:=exp_pos _
 unfold p
 split
 ·have hx:exp (-q)≤1:=exp_le_one_iff.mpr (by linarith)
  constructor<;> linarith [exp_pos (-q)]
 constructor
 ·positivity
 have hm:0< t+1:=by positivity
 field_simp
 linarith
lemma L40a_m32 (avd:NoHits) (P Q H:Fam n) (A:ℕ)
  (ha:4≤A) (hH:∀U∈H,U.card=A) (hn:0< d n)
  (q h:ℝ) (hq:0≤ q)
  {m:ℕ} (z:Fin m→Block n) (hz:Function.Injective z)
  (t δ b:ℝ) (ht:0≤ t) (ht':t≤1/4) (he:0≤δ) (he':δ≤1/2)
  (hδ:8*δ≤ eps n/100):
  let B:=A-1
  let R:=leftV H
  let V:=nu R.card B
  let xi:=h/2-q*V*d B/d n
  let cnt:=num (P∪Q) (fun U=>U.card=B∧U⊆R)
  let safe:=num P (fun U=>U.card=B)+num Q (fun U=>U.card=B) - 2*bigJ B P Q
  let f:=((inside (H∪(P∪Q))).card:ℝ)
  let a:=-nu n A+q*(A*nu n A-V)+xi*f+d n*xi^2/2+q^2*V/2 -
   q*cnt - safe*n/pwr B
  let v:=forcePhi A H (P∪Q) R q h
  let T:=(univ:Block n).powersetCard A\H∪
   (R.powersetCard B\(P∪Q))
  let O:=T\univ.image z
  let F:=fun U:Block n=>(pairs U\inside (H∪(P∪Q)))∪
   (if U.card=B then {U} else ∅)
  let p:=L40a_m218 n B q h
  let l:=-q*cnt+h*(f - d n/2)+(d n - f)*log ((exp h+1)/2)
  let l₀:=h*f/2+d n*h^2/8 - q*cnt
  let S0:=nu n A+q*V - q^2*V/2+q*V*d B*(h/2+f/d n)+b
  let D0:=q*A*nu n A+(q*V*d B)^2/(2*d n)
  let E:=fun i=>F (z i)
  let J:=(univ:Finset (Fin m×Fin m)).filter
   fun ij=> ij.1< ij.2∧¬Disjoint (E ij.1) (E ij.2)
  let cov:=fun ij:Fin m×Fin m=>
   allOn p (E ij.1∪E ij.2) - allOn p (E ij.1)*allOn p (E ij.2)
  univ.image z⊆T→
  safe*n/pwr B≤ b→(Q=∅→ b=safe*n/pwr B)→
  |l-l₀|≤δ→(Q=∅→(∑U∈O,allOn p (F U))≤δ)→
  (∀i,(E i).Nonempty)→
  (∀i,(∑j∈univ with ¬Disjoint (E i) (E j),allOn p (E j))≤ t)→
  |(∑i,allOn p (E i))-S0|≤δ→(∑i,(allOn p (E i))^2)≤δ→
  (∑ij∈J,cov ij)-D0≤δ→ t*(∑ij∈J,cov ij)≤δ→
  ∀D⊆J,
   let corr:=∑ij∈D,
    let U:=E ij.1∪E ij.2
    allOn p U*(∑k∈univ with k≠ij.1∧k≠ij.2∧¬Disjoint (E k) U,
     allOn p (E k\U))
   (-δ)≤(∑ij∈D,cov ij)-D0→ corr≤δ→
   v≤ exp (a+eps n/100)∧(Q=∅→ exp (a - eps n/100)≤ v):=by
 intro B R V xi cnt safe f a v T O F p l l₀ S0 D0 E J cov
  hsub hb hb' hl hu hE hm' hS hs hD hsmall D hd corr hD' hc
 let s:=(allG n).filter (fun G=> proper G (H∪(P∪Q)))
 let g:=fun (U:Block n) (G:Graph n)=>
  (if U.card=B then 1-exp (-q) else 1)*
   (if indep G U then (1:ℝ) else 0)
 let w:=fun G:Graph n=> exp (-q*cnt+h*(edgeCount G - d n/2))/s.card
 have hp:∀e,0≤ p e∧p e<1:=L40a_m31 q h hq B
 have hm (K:Fam n) (_:K⊆univ.image z∪O):
   (∑G∈s,w G*∏i∈K,g i G)=exp l*∏e∈K.biUnion F,p e:=
  L40a_m26 (H∪(P∪Q)) K B (by unfold B; omega) (1-exp (-q)) h (-q*cnt)
 have hv:(∑G∈s,w G*∏i∈univ.image z∪O,(1 - g i G))=v:=by
  have ht0:univ.image z∪O=T:=by
   rw[Finset.union_comm]
   exact sdiff_union_of_subset hsub
  rw[ht0]
  exact L40a_m30 H (P∪Q) A B (by unfold B; omega) hH R q h
 have hr:=L40a_m12 avd p hp F z hz O disjoint_sdiff s w g
  t l l₀ S0 D0 δ (Q=∅) hm ht ht' he he' hl hu
  hE hm' hS hs hD hsmall D hd hD' hc
 rw[hv] at hr
 have h0:l₀-S0+D0=a+safe*n/pwr B - b:=by
  have hx:=L40a_m10 (nu n A) A V (d n) (d B) f q h cnt b hn
  change l₀-S0+D0=-nu n A+q*(A*nu n A-V)+xi*f+d n*xi^2/2+
   q^2*V/2 - q*cnt - b at hx
  rw[hx]
  unfold a
  ring
 constructor
 ·exact hr.1.trans (exp_le_exp.mpr (by linarith only[h0,hb,hδ]))
 intro hQ
 exact (exp_le_exp.mpr (by linarith only[h0,hb' hQ,hδ])).trans (hr.2 hQ)
lemma L40a_m33 {x:ℝ} (hx:|x|≤1):
  |exp x - (1+x+x^2/2)|≤|x|^3/4:=by
 have ht:=exp_bound hx (show 0<3 by decide)
 rw[show Finset.range 3={0,1,2} by decide] at ht
 norm_num [Nat.factorial_succ] at ht
 rw[abs_le] at ht ⊢
 constructor<;> linarith [pow_nonneg (abs_nonneg x) 3]
lemma L40a_m34 (q:ℝ) (h0:0≤ q) (h1:q≤1):
  let β:=1-exp (-q)
  0≤β∧β≤ q∧|β - q+q^2/2|≤ q^3/4:=by
 intro β
 have h:|-q|≤1:=by rw[abs_neg,abs_of_nonneg h0]; exact h1
 have hh:=L40a_m33 h
 rw[abs_neg,abs_of_nonneg h0,abs_le] at hh
 unfold β
 refine ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)),?_,?_⟩
 ·linarith only[add_one_le_exp (-q)]
 rw[abs_le]
 constructor<;> linarith only[hh]
lemma L40a_m35 {x:ℝ} (hx:|x|≤1):
  let C:=(exp x+exp (-x))/2
  0≤C-1∧C-1≤ x^2∧|log C - x^2/2|≤2*|x|^3:=by
 intro C
 have h1:=L40a_m33 hx
 have h₂:=L40a_m33 (show |-x|≤1 by rwa [abs_neg])
 rw[abs_le] at h1
 rw[abs_neg,abs_le] at h₂
 have h3:|x|^3≤ x^2:=by
  rw[show |x|^3=|x|^2*|x| by ring,sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg x) hx
 have h4:0≤C-1:=by unfold C; linarith only[h1,h₂,h3,sq_nonneg x]
 have h5:C-1≤ x^2:=by unfold C; linarith only[h1,h₂,h3,sq_nonneg x]
 refine ⟨h4,h5,?_⟩
 have hp:0<C:=by linarith only[h4]
 have hlo:C-1-(C-1)^2≤1-C⁻¹:=by
  have ht:0≤(C-1)^3:=pow_nonneg h4 _
  field_simp
  linarith only[ht]
 have h6:(C-1)^2≤|x|^3:=by
  calc
   _≤(x^2)^2:=pow_le_pow_left₀ h4 h5 2
   _=|x|^3*|x|:=by
    rw[show |x|^3*|x|=(|x|^2)^2 by ring,sq_abs]
   _≤_:=mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) hx
 have h7:-( |x|^3/4)≤C-1-x^2/2∧C-1-x^2/2≤|x|^3/4:=by
  unfold C
  constructor<;> linarith only[h1,h₂]
 rw[abs_le]
 constructor<;> linarith only[hlo,h6,h7,one_sub_inv_le_log_of_pos hp,
  log_le_sub_one_of_pos hp,pow_nonneg (abs_nonneg x) 3]
lemma L40a_m36 (h:ℝ) (hh:|h|≤1):
  |log ((exp h+1)/2) - (h/2+h^2/8)|≤|h|^3:=by
 let x:=h/2
 have hx:|x|=|h|/2:=by unfold x; rw[abs_div]; norm_num
 have h1:=(L40a_m35 (show |x|≤1 by linarith only[hx,hh])).2.2
 have he:(exp h+1)/2=exp x*((exp x+exp (-x))/2):=by
  rw[←mul_div_assoc,mul_add,←exp_add,←exp_add,show x+x=h by
   unfold x; ring,show x+-x=0 by ring,exp_zero]
 rw[he,log_mul (exp_pos x).ne' (by positivity:
  (exp x+exp (-x))/2≠0),log_exp]
 rw[hx] at h1
 rw[abs_le] at h1 ⊢
 unfold x at h1 ⊢
 constructor<;> linarith only[h1,pow_nonneg (abs_nonneg h) 3]
lemma L40a_m37 (f N c h:ℝ) (hf:0≤ f) (hN:f≤N) (hh:|h|≤1):
  |(c+h*(f-N/2)+(N-f)*log ((exp h+1)/2)) -
   (h*f/2+N*h^2/8+c)|≤ f*h^2+N*|h|^3:=by
 have h0:0≤N-f:=sub_nonneg.mpr hN
 have he:=abs_le.mp (L40a_m36 h hh)
 have hp:=mul_nonneg hf (sq_nonneg h)
 have hq:=mul_nonneg hf (pow_nonneg (abs_nonneg h) 3)
 rw[abs_le]
 constructor<;> linarith only[hp,hq,L40a_m226 he.1 h0,
  L40a_m226 he.2 h0]
lemma L40a_m38 (h:ℝ) (hh:|h|≤1):
  let p:=exp h/(exp h+1)
  |log (2*p) - h/2|≤2*h^2:=by
 intro p
 have h1:|h|^3≤ h^2:=by
  rw[show |h|^3=|h|^2*|h| by ring,sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg h) hh
 have he:2*p=exp h/((exp h+1)/2):=by
  unfold p
  field_simp
 rw[he,log_div (exp_pos _).ne' (by positivity:
  (exp h+1)/2≠0),log_exp,abs_le]
 have ht:=abs_le.mp (L40a_m36 h hh)
 constructor<;> linarith only[ht,h1,sq_nonneg h]
lemma L40a_m39 (h:ℝ) (hh:|h|≤1/4) (m:ℕ) (hm:m*|h|≤1/2):
  let p:=exp h/(exp h+1)
  (1:ℝ)/2≤(2*p)^m∧(2*p)^m≤2∧
   |(2*p)^m-1-m*h/2|≤((m:ℝ)^2+2*m)*h^2:=by
 intro p
 have hp:0<2*p:=by unfold p; positivity
 let u:=log (2*p)
 have hu:|u-h/2|≤2*h^2:=L40a_m38 h (by linarith)
 have huabs:|u|≤|h|:=by
  have h1:h^2≤|h|/4:=by
   have hh':=L40a_m226 hh (abs_nonneg h)
   rw[←sq,sq_abs] at hh'
   linarith only[hh']
  rw[abs_le] at hu ⊢
  constructor<;> linarith only[hu,h1,le_abs_self h,neg_le_abs h]
 have hm₀:=Nat.cast_nonneg (α:=ℝ) m
 have hmu:|m*u|≤ m*|h|:=by
  rw[abs_mul,abs_of_nonneg hm₀]
  exact L40a_m226 huabs hm₀
 have hμ:=hmu.trans hm
 have hb:exp (m*u)=(2*p)^m:=by
  unfold u
  rw[exp_nat_mul,exp_log hp]
 rw[←hb]
 have hw:=abs_le.mp hμ
 have hs:=abs_le.mp (abs_exp_sub_one_sub_id_le (show |m*u|≤1 by linarith))
 have hu2:(m*u)^2≤(m*|h|)^2:=by
  rw[←sq_abs (m*u)]
  exact pow_le_pow_left₀ (abs_nonneg _) hmu 2
 have hq:(m*|h|)^2≤(1/2:ℝ)^2:=
  pow_le_pow_left₀ (by positivity) hm 2
 refine ⟨by linarith only[add_one_le_exp (m*u),hw],?_,?_⟩
 ·linarith only[hs,hu2,hq,hw]
 rw[mul_pow,mul_pow,sq_abs] at hu2
 rw[abs_le] at hu ⊢
 constructor<;> linarith only[hs,hu2,L40a_m226 hu.1 hm₀,
  L40a_m226 hu.2 hm₀]
lemma L40a_m44 (P:Fam n) (A:ℕ) (hp:∀U∈P,U.card≤A):
  ((inside P).card:ℝ)≤P.card*(A:ℝ)^2:=by
 have hm:(inside P).card≤P.card*A^2:=by
  refine card_biUnion_le.trans ?_
  have hh:(∑U∈P,(pairs U).card)≤∑_U∈P,A^2:=by
   apply sls
   intro U hu
   rw[pairs,cpc]
   exact (Nat.choose_le_pow _ 2).trans (Nat.pow_le_pow_left (hp U hu) 2)
  simpa using hh
 exact_mod_cast hm
lemma L40a_m45 (u:ThinSetup n A k H j r)
  (P:Fam n) (hP:P=∅∨∃i∈(sparseTrial A k H j r).C,i.2=P):
  P.card≤ n∧(∀U∈P,U.card≤A-1)∧disj P∧admissS H P:=by
 rcases hP with rfl | ⟨i,hi,rfl⟩
 ·simp[disj,admissS]
 change i∈tokens (matchings H j) (k-j) (A-1) r (admissS H) at hi
 obtain ⟨_,_,hs,ha⟩:=mf.mp hi
 simp only[shapes,bins,mf] at hs
 have hb:=hs.1.2
 have hk:=u.hk.2.1
 refine ⟨?_,fun U hU=>(hb.2.2.2 U hU).2,hb.1,ha⟩
 rw[hb.2.2.1]
 omega
lemma L40a_m47 (P Q:Fam n) (B:ℕ):
  let a:=num P (fun U=>U.card=B∧∀V∈Q,4*(U∩V).card≤3*B)
  let b:=num Q (fun V=>V.card=B∧∀U∈P,4*(U∩V).card≤3*B)
  let safe:=num P (fun U=>U.card=B)+num Q (fun V=>V.card=B) - 2*bigJ B P Q
  safe≤ a+b∧(Q=∅→ a+b=safe):=by
 intro a b safe
 let J:=(P×ˢQ).filter (fun z=>3*B<4*(z.1∩z.2).card)
 let X:=P.filter (fun U=>U.card=B∧∀V∈Q,4*(U∩V).card≤3*B)
 let Y:=Q.filter (fun V=>V.card=B∧∀U∈P,4*(U∩V).card≤3*B)
 have hx:(P.filter (fun U=>U.card=B))⊆X∪J.image Prod.fst:=by
  intro U hU
  obtain ⟨hu,hb⟩:=mf.mp hU
  apply mu.mpr
  by_cases hh:∀V∈Q,4*(U∩V).card≤3*B
  ·exact Or.inl (mf.mpr ⟨hu,hb,hh⟩)
  push Not at hh
  obtain ⟨V,hv,h⟩:=hh
  exact Or.inr (mem_image.mpr ⟨(U,V),
   mf.mpr ⟨mem_product.mpr ⟨hu,hv⟩,h⟩,rfl⟩)
 have hy:(Q.filter (fun V=>V.card=B))⊆Y∪J.image Prod.snd:=by
  intro V hV
  obtain ⟨hv,hb⟩:=mf.mp hV
  apply mu.mpr
  by_cases hh:∀U∈P,4*(U∩V).card≤3*B
  ·exact Or.inl (mf.mpr ⟨hv,hb,hh⟩)
  push Not at hh
  obtain ⟨U,hu,h⟩:=hh
  exact Or.inr (mem_image.mpr ⟨(U,V),
   mf.mpr ⟨mem_product.mpr ⟨hu,hv⟩,h⟩,rfl⟩)
 constructor
 ·have hbound {s Z:Fam n} (p:Block n×Block n→Block n)
    (h:s⊆Z∪J.image p):(s.card:ℝ)≤(Z.card:ℝ)+J.card:=by
   have h1:=(clc h).trans (card_union_le _ _)
   have h₂:(J.image p).card≤J.card:=card_image_le
   exact_mod_cast (show s.card≤Z.card+J.card by omega)
  have hn {α:Type} (S:Finset α) (p:α→Prop) [dp:DecidablePred p]:
    num S p=((S.filter p).card:ℝ):=by
   have hd':dp=(fun i=> propDecidable (p i)):=Subsingleton.elim _ _
   subst dp
   rfl
  have hj:bigJ B P Q=(J.card:ℝ):=
   hn (P×ˢQ) (fun z=>3*B<4*(z.1∩z.2).card)
  have ha:a=(X.card:ℝ):=
   hn P (fun U=>U.card=B∧∀V∈Q,4*(U∩V).card≤3*B)
  have hb:b=(Y.card:ℝ):=
   hn Q (fun V=>V.card=B∧∀U∈P,4*(U∩V).card≤3*B)
  have h1:num P (fun U=>U.card=B)≤ a+bigJ B P Q:=by
   rw[ha,hj,hn P (fun U=>U.card=B)]
   exact hbound Prod.fst hx
  have h₂:num Q (fun U=>U.card=B)≤ b+bigJ B P Q:=by
   rw[hb,hj,hn Q (fun V=>V.card=B)]
   exact hbound Prod.snd hy
  unfold safe
  linarith only[h1,h₂]
 intro h
 unfold a b safe
 have hz {α:Type} (p:α→Prop):num ∅ p=0:=by simp[num]
 simp[h,hz,bigJ]
lemma L40a_m48 {α:Type} [DecidableEq α] (s:Finset α):
  ∃(m:ℕ) (z:Fin m→α),Function.Injective z∧univ.image z=s:=by
 let e:=Fintype.equivFin ↥s
 refine ⟨_,fun i=>(e.symm i).val,?_,?_⟩
 ·intro i j h
  have h':e.symm i=e.symm j:=Subtype.val_injective h
  simpa using congrArg e h'
 ext x
 constructor
 ·intro h
  obtain ⟨i,_,rfl⟩:=mem_image.mp h
  exact (e.symm i).property
 intro hx
 exact mem_image.mpr ⟨e ⟨x,hx⟩,mem_univ _,by simp⟩
lemma L40a_m50 (k:ℕ):d (k+1)=d k+k:=by
 unfold d
 have h:(k+1).choose 2=k.choose 1+k.choose 2:=Nat.choose_succ_succ k 1
 rw[h]
 simp[add_comm]
lemma L40a_m51 (M k:ℕ) (h:k≤M):
  nu M k*((M:ℝ)-k)=nu M (k+1)*(k+1:ℝ)*pwr k:=by
 have hc:=Nat.choose_succ_right_eq M k
 have hc':((M.choose (k+1)):ℝ)*(k+1:ℝ)=(M.choose k:ℝ)*((M:ℝ)-k):=by
  rw[←Nat.cast_sub h]
  exact_mod_cast hc
 unfold nu pwr
 rw[L40a_m50,show -(d k+k)=-d k - (k:ℝ) by ring,
  rpow_sub L40a_m231,rpow_natCast]
 have hp:0<(2:ℝ)^k:=by positivity
 field_simp
 linarith only[hc',congrArg (fun z=> z*(2:ℝ)^(-d k)) hc']
lemma L40a_m56 {ι α:Type} (I:Finset ι) (p:α→ℝ)
  (hp:∀e,0≤ p e∧p e<1) (E:ι→Finset α) (a b:ℝ)
  (ha:0≤ a) (he:∀i∈I,allOn p (E i)≤ a)
  (hs:(∑i∈I,allOn p (E i))≤ b):
  (∑i∈I,(allOn p (E i))^2)≤ a*b:=by
 refine le_trans ?_ (L40a_m226 hs ha)
 rw[mul_sum]
 apply sls
 intro i hi
 rw[sq]
 exact L40a_m225 (he i hi) (prod_nonneg fun e _=>(hp e).1)
lemma L40a_m57 (P:Fam n) (U:Block n) (B:ℕ) (hb:4≤B)
  (hu:B≤U.card)
  (hk:(pairs U∩P).card≤1∨
   (U.card=B+1∧∃W:Block n,W.card=B∧pairs U∩P=pairs W)):
  B≤(pairs U\P).card:=by
 have hc:=card_sdiff_add_card_inter (pairs U) P
 have h0:(pairs U).card=U.card.choose 2:=cpc _ U
 rcases hk with hk | ⟨h1,W,hW,h⟩
 ·have hx:B+1≤B.choose 2:=by
   have he:B.choose 2*2=B*(B-1):=by
    simpa using Nat.choose_succ_right_eq B 1
   have ht:=Nat.mul_le_mul_left B (show 3≤B-1 by omega)
   omega
  have hy:=Nat.choose_le_choose 2 hu
  omega
 have hw:(pairs U∩P).card=B.choose 2:=by
  rw[h,pairs,cpc,hW]
 have he:(B+1).choose 2=B+B.choose 2:=by
  simpa using Nat.choose_succ_succ B 1
 rw[h1,he] at h0
 omega
lemma L40a_m108 (U:Block n) (F:Fam n) (B:ℕ) (hb:4≤B) (p β:ℝ):
  let E:=(pairs U\F)∪(if U.card=B then {U} else ∅)
  let v:=fun e:Block n=> if e.card=B then β else p
  allOn v E=(if U.card=B then β else 1)*p^(pairs U\F).card:=by
 intro E v
 let M:=pairs U\F
 let D:Fam n:=if U.card=B then {U} else ∅
 have he (e:Block n) (h:e∈M):e.card≠B:=by
  have h1:=(mc.mp (msd.mp h).1).2
  exact ne_of_eq_of_ne h1 (L40a_m239 hb).symm
 have hd:Disjoint M D:=by
  apply Finset.disjoint_left.mpr
  intro e hx hy
  unfold D at hy
  split at hy
  ·have hx':=Finset.mem_singleton.mp hy
   subst e
   exact he _ hx (by assumption)
  exact Finset.notMem_empty _ hy
 have h1:(∏e∈M,v e)=p^M.card:=by
  have hprod:(∏e∈M,v e)=∏_e∈M,p:=
   prod_congr rfl fun e h=> if_neg (he e h)
  rw[hprod,prod_const]
 have h₂:(∏e∈D,v e)=if U.card=B then β else 1:=by
  by_cases hu:U.card=B<;> simp[D,hu,v]
 change (∏e∈M∪D,v e)=_
 rw[prod_union hd,h1,h₂,mul_comm]
lemma L40a_m58 (B:ℕ) (hB:4≤B) (F:Fam n) (U:Block n)
  (q h:ℝ) (hh:|h|≤1/4) (hm:B*|h|≤1/2)
  (hk:B≤(pairs U\F).card):
  let E:=(pairs U\F)∪(if U.card=B then {U} else ∅)
  let p:=L40a_m218 n B q h
  allOn p E≤2/pwr B:=by
 intro E p
 let M:=pairs U\F
 let t:=exp h/(exp h+1)
 have ht:0< t:=by unfold t; positivity
 have ht':t≤1:=by
  unfold t
  rw[div_le_iff₀ (by positivity)]
  linarith
 have hv:allOn p E=(if U.card=B then 1-exp (-q) else 1)*t^M.card:=
  L40a_m108 U F B hB t (1-exp (-q))
 rw[hv]
 have h₂:(if U.card=B then 1-exp (-q) else 1)≤1:=by
  split
  ·exact sub_le_self _ (exp_pos _).le
  exact le_rfl
 refine (mul_le_of_le_one_left (pow_nonneg ht.le _) h₂).trans ?_
 have h3:t^M.card≤ t^B:=by
  have hx:M.card=B+(M.card-B):=(Nat.add_sub_of_le hk).symm
  rw[hx,pow_add]
  exact mul_le_of_le_one_right (pow_nonneg ht.le _) (pow_le_one₀ ht.le ht')
 refine h3.trans ?_
 unfold pwr
 rw[le_div_iff₀ (by positivity),←mul_pow,mul_comm t]
 exact (L40a_m39 h hh B hm).2.1
lemma L40a_m61 (n μ q V f N d h b S δ T:ℝ)
  (hn:1≤ n) (ht:1≤T) (hμ:μ≤ n) (hv:q*V≤T^2*n)
  (hq:0≤ q) (hV:0≤V)
  (hf:f≤N) (hN:0<N) (hd:0≤ d) (hd':d≤T)
  (hh:h≤1) (hb:b≤T) (he:δ≤1)
  (hs:|S-(μ+q*V - q^2*V/2+q*V*d*(h/2+f/N)+b)|≤δ):
  S≤6*T^3*n:=by
 have ht0:0≤T:=(zero_lt_one.trans_le ht).le
 have hn0:0≤ n:=zero_le_one.trans hn
 have h0:f/N≤1:=by rw[div_le_iff₀ hN,one_mul]; exact hf
 have hx:q*V*d*(h/2+f/N)≤T^2*n*T*2:=by
  calc
   _≤ q*V*d*2:=L40a_m226 (by linarith only[hh,h0]) (by positivity)
   _≤_:=L40a_m225 (mul_le_mul hv hd' hd (by positivity)) (by norm_num)
 have h1:T^2*n≤T^3*n:=L40a_m225
  (L40a_m228 ht (by decide:2≤3)) hn0
 have h₂:n≤T^3*n:=le_mul_of_one_le_left hn0 (one_le_pow₀ ht)
 have h3:T≤T^3*n:=by
  have hh':=L40a_m228 ht (by decide:1≤3)
  rw[pow_one] at hh'
  exact hh'.trans (le_mul_of_one_le_right (by positivity) hn)
 have hz:=mul_nonneg (sq_nonneg q) hV
 linarith only[hμ,hv,hb,he,hn,(abs_le.mp hs).2,hx,h1,h₂,h3,hz]
lemma L40a_m64 (e:Block n) (s:ℕ) (hs:2≤ s) (K:Fam n):
  let Y:=K.filter (fun U=> e∈pairs U∧U.card=s)
  (Y.card:ℝ)*d n≤(n.choose s:ℝ)*d s:=by
 intro Y
 by_cases he:e.card=2
 ·let R:=(univ:Block n)\e
  have hu (U:Block n) (h:U∈Y):e⊆U∧U.card=s:=
   ⟨(mc.mp (mf.mp h).2.1).1,(mf.mp h).2.2⟩
  have hc:Y.card≤(R.powersetCard (s-2)).card:=by
   apply card_le_card_of_injOn (fun U=>U\e)
   ·intro U hU
    have ht:=hu U hU
    exact mc.mpr
     ⟨sdiff_subset_sdiff_left _ (subset_univ _),
     by rw[card_sdiff_of_subset ht.1,ht.2,he]⟩
   intro U hU V hV heq
   change U\e=V\e at heq
   calc
    U=U\e∪e:=(sdiff_union_of_subset (hu U hU).1).symm
    _=V:=by rw[heq,sdiff_union_of_subset (hu V hV).1]
  unfold R at hc
  rw[cpc,card_sdiff_of_subset (subset_univ _),
   he,card_univ,Fintype.card_fin] at hc
  have ht:Y.card*n.choose 2≤ n.choose s*s.choose 2:=by
   rw[Nat.choose_mul hs,mul_comm Y.card]
   exact Nat.mul_le_mul_left _ hc
  unfold d
  exact_mod_cast ht
 have h0:Y=∅:=by
  ext U
  constructor
  ·intro h
   exact (he (mc.mp (mf.mp h).2.1).2).elim
  intro h
  exact (Finset.notMem_empty _ h).elim
 rw[h0,card_empty,Nat.cast_zero,zero_mul]
 unfold d
 positivity
lemma L40a_m65 (e:Block n) (s:ℕ) (hs:2≤ s) (K:Fam n)
  (a:ℝ) (ha:0≤ a) (hN:0< d n):
  (∑U∈K,if e∈pairs U∧U.card=s then 4*a*(2:ℝ)^(-d s) else 0)≤
   4*a*nu n s*d s/d n:=by
 rw[←sum_filter,sum_const,nsmul_eq_mul,le_div_iff₀ hN]
 have hm:=L40a_m225 (L40a_m64 e s hs K)
  (by positivity:0≤4*a*(2:ℝ)^(-d s))
 unfold nu
 linarith only[hm]
lemma L40a_m66 (P:Fam n) (hd:disj P) (e:Block n):
  let L1:=e.biUnion (fun a=>(P.filter (fun U=> a∈U)).image (fun U=>U∪e))
  L1.card≤ e.card:=by
 intro L1
 have h (a:Fin n):(P.filter (fun U=> a∈U)).card≤1:=by
  apply card_le_one.mpr
  intro U hU V hV
  obtain ⟨hu,ha⟩:=mf.mp hU
  obtain ⟨hv,hb⟩:=mf.mp hV
  by_contra hne
  exact Finset.disjoint_left.mp (hd hu hv hne) ha hb
 refine card_biUnion_le.trans ?_
 calc
  _≤∑_a∈e,1:=by
   apply sls
   intro a _
   exact card_image_le.trans (h a)
  _=_:=by simp
lemma L40a_m67 (U W e:Block n) (h1:W⊆U) (h₂:U.card=W.card+1)
  (hu:e∈pairs U) (hw:e∉pairs W):
  U=W∪e∧∃a∈e,a∈W:=by
 have h:=mc.mp hu
 have he:¬e⊆W:=fun h'=> hw (mc.mpr ⟨h',h.2⟩)
 have hc:(U\W).card=1:=by rw[card_sdiff_of_subset h1,h₂]; omega
 obtain ⟨b,hb⟩:=card_eq_one.mp hc
 have he':b∈e:=by
  by_contra hn
  apply he
  intro a ha
  by_contra ha'
  have ht:a∈U\W:=msd.mpr ⟨h.1 ha,ha'⟩
  rw[hb,Finset.mem_singleton] at ht
  exact hn (ht ▸ ha)
 constructor
 ·ext a
  constructor
  ·intro ha
   apply mu.mpr
   by_cases hw':a∈W
   ·exact Or.inl hw'
   have ht:a∈U\W:=msd.mpr ⟨ha,hw'⟩
   rw[hb,Finset.mem_singleton] at ht
   exact Or.inr (ht.symm ▸ he')
  exact fun ha=> union_subset h1 h.1 ha
 by_contra hn
 push Not at hn
 have hx:e⊆U\W:=fun a ha=> msd.mpr ⟨h.1 ha,hn a ha⟩
 have hc':=clc hx
 rw[h.2,hb] at hc'
 simp at hc'
lemma L40a_m68 (U:Block n) (s:ℕ) (hu:U.card=s) (F:Fam n)
  (hF:(pairs U∩F).card≤1) (p:ℝ) (_hp:0≤ p)
  (h:∀k≤ s.choose 2,(2*p)^k≤2):
  p^(pairs U\F).card≤4*(2:ℝ)^(-d s):=by
 let k:=(pairs U\F).card
 let j:=(pairs U∩F).card
 have hc:k+j=s.choose 2:=by
  unfold k j
  rw[card_sdiff_add_card_inter,pairs,cpc,hu]
 have h1:(2:ℝ)^j≤2:=by
  have hh:=L40a_m228 L40a_m230 (show j≤1 from hF)
  rwa [pow_one] at hh
 unfold d
 rw[rpow_neg L40a_m229,rpow_natCast,←div_eq_mul_inv]
 apply (le_div_iff₀ (by positivity)).mpr
 change p^k*(2:ℝ)^(s.choose 2)≤4
 rw[←hc,pow_add,←mul_assoc,mul_comm (p^k),←mul_pow]
 exact (mul_le_mul (h k (by omega)) h1 (by positivity)
  L40a_m229).trans (by norm_num)
lemma L40a_m70 (A B:ℕ) (ha:A=B+1) (hB:4≤B)
  (K P Q F:Fam n) (hP:disj P) (hQ:disj Q)
  (E:Block n→Fam n) (he:∀U,E U=
   (pairs U\F)∪(if U.card=B then {U} else ∅))
  (hU:∀U∈K,U.card=A∨U.card=B)
  (hk:∀U∈K,(pairs U∩F).card≤1∨(U.card=A∧
   ∃W∈P∪Q,W.card=B∧W⊆U∧pairs U∩F=pairs W))
  (w:Block n→ℝ) (M q:ℝ) (hM:0≤M) (hq:0≤ q)
  (hm:∀U∈K,w U≤M)
  (hw:∀U∈K,(pairs U∩F).card≤1→
   w U≤4*(if U.card=B then q else 1)*(2:ℝ)^(-d U.card))
  (hN:0< d n) (e:Block n):
  (∑U∈K with e∈E U,w U)≤
   5*M+4*1*nu n A*d A/d n+4*q*nu n B*d B/d n:=by
 let L1:=fun R:Fam n=>
  e.biUnion (fun a=>(R.filter (fun W=> a∈W)).image (fun W=>W∪e))
 let X:Fam n:=if e.card=2 then L1 P∪L1 Q else {e}
 have hX:X.card≤5:=by
  unfold X
  split
  ·have hp:(L1 P).card≤ e.card:=L40a_m66 P hP e
   have hq:(L1 Q).card≤ e.card:=L40a_m66 Q hQ e
   have ht:=card_union_le (L1 P) (L1 Q)
   omega
  simp
 have hx:(∑U∈K,if U∈X then M else 0)≤5*M:=by
  rw[←sum_filter,sum_const,nsmul_eq_mul]
  apply L40a_m225 _ hM
  have ht:K.filter (fun U=>U∈X)⊆X:=fun _ h=>(mf.mp h).2
  exact_mod_cast (clc ht).trans hX
 have hstar (U:Block n) (hu:U∈K) (hee:e∈E U) (hu':U∉X):
   e∈pairs U∧(pairs U∩F).card≤1:=by
  rw[he] at hee
  rcases mu.mp hee with hw' | hw'
  ·obtain ⟨he1,he2⟩:=msd.mp hw'
   refine ⟨he1,?_⟩
   rcases hk U hu with h | ⟨hh,W,hW,hb,hs,hc⟩
   ·exact h
   have hwe:e∉pairs W:=by
    rw[←hc]
    exact fun h=> he2 (mi.mp h).2
   obtain ⟨hU',a,hea,hwa⟩:=L40a_m67 U W e hs (hh.trans (ha.trans (congrArg Nat.succ hb.symm))) he1 hwe
   have hx' (R:Fam n) (hr:W∈R):U∈L1 R:=
    mbu.mpr ⟨a,hea,mem_image.mpr
     ⟨W,mf.mpr ⟨hr,hwa⟩,hU'.symm⟩⟩
   exfalso
   apply hu'
   unfold X
   rw[if_pos (mc.mp he1).2,mu]
   exact (mu.mp hW).imp (hx' P) (hx' Q)
  split at hw'
  ·have he':=Finset.mem_singleton.mp hw'
   have hc:e.card≠2:=by rw[he']; omega
   exact (hu' (by unfold X; rw[if_neg hc]; exact Finset.mem_singleton.mpr he'.symm)).elim
  exact (Finset.notMem_empty _ hw').elim
 have h1:=L40a_m65 e A ((L40a_m249 hB).trans ((Nat.le_succ B).trans ha.ge)) K 1 zero_le_one hN
 have h₂:=L40a_m65 e B (L40a_m249 hB) K q hq hN
 refine le_trans ?_ (add_le_add (add_le_add hx h1) h₂)
 rw[sum_filter,←sum_add_distrib,←sum_add_distrib]
 apply sls
 intro U hu
 by_cases h:e∈E U
 ·rw[if_pos h]
  by_cases h':U∈X
  ·rw[if_pos h']
   exact (hm U hu).trans ((le_add_of_nonneg_right
    (by split<;> positivity)).trans (le_add_of_nonneg_right (by split<;> positivity)))
  obtain ⟨h0,hf⟩:=hstar U hu h h'
  refine (hw U hu hf).trans ?_
  rcases hU U hu with hu' | hu'
  ·simp[h',h0,hu',L40a_m253 ha]
  ·simp[h',h0,hu',(L40a_m253 ha).symm]
 rw[if_neg h]
 split_ifs<;> positivity
lemma L40a_m71 {ι α:Type} [DecidableEq α] (s:Finset ι)
  (E:ι→Finset α) (w:ι→ℝ) (hw:∀i∈s,0≤ w i)
  (M:ℝ) (hs:∀e,(∑i∈s with e∈E i,w i)≤M) (U:Finset α):
  (∑i∈s with ¬Disjoint U (E i),w i)≤U.card*M:=by
 have h:=sls (s:=U) (fun e _=> hs e)
 rw[sum_const,nsmul_eq_mul] at h
 refine le_trans ?_ h
 simp only[sum_filter]
 rw[sum_comm (s:=U)]
 apply sls
 intro i hi
 have hn (e:α) (_:e∈U):0≤ if e∈E i then w i else 0:=by
  split
  ·exact hw i hi
  exact le_rfl
 split
 ·rename_i h
  obtain ⟨e,he,he'⟩:=not_disjoint_iff.mp h
  have ht:=single_le_sum hn he
  rwa [if_pos he'] at ht
 exact sum_nonneg hn
lemma L40a_m72 (N n A μ V q d d' W:ℝ)
  (hn:1≤ n) (hW:1≤W) (hn':n^2/4≤N)
  (hA:0≤A) (hA':A≤W)
  (hμ:0≤μ) (hμ':μ≤ n) (hq:0≤ q) (hV:0≤V)
  (hV':q*V≤W^2*n) (hμq:q*μ≤W)
  (hd:0≤ d) (hd':d≤W) (hc:0≤ d') (hc':d'≤W):
  5*(W/n^2)+4*1*μ*d/N+4*q*V*d'/N≤40*W^3/n∧
  q*A*μ+(q*V*d')^2/(2*N)≤3*W^6:=by
 have hp:=zero_lt_one.trans_le hn
 have hw:=zero_lt_one.trans_le hW
 have hN:0<N:=by linarith only[hn',show 0< n^2 by positivity]
 have hw':W≤W^3:=by simpa using L40a_m228 hW (by decide:1≤3)
 have hx:5*(W/n^2)≤5*W^3/n:=by
  have hh:=le_mul_of_one_le_right (by positivity:0≤W^3) hn
  rw[←mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
  linarith only[L40a_m225 (hw'.trans hh) hp.le]
 have h1:4*1*μ*d/N≤16*W^3/n:=by
  have hh:=mul_le_mul hμ' (hd'.trans hw') hd hp.le
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hn') ?_
  field_simp
  linarith only[hh]
 have h₂:4*q*V*d'/N≤16*W^3/n:=by
  have hh:=mul_le_mul hV' hc' hc (by positivity)
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hn') ?_
  field_simp
  linarith only[hh]
 constructor
 ·refine (add_le_add (add_le_add hx h1) h₂).trans ?_
  rw[←add_div,←add_div]
  exact L40a_m227
   (by linarith only[show 0≤W^3 by positivity]) hp.le
 have h3:(q*V*d')^2/(2*N)≤2*W^6:=by
  have hh:=pow_le_pow_left₀ (by positivity) (mul_le_mul hV' hc' hc (by positivity)) 2
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only[hh,L40a_m226 hn' (by positivity:0≤W^6)]
 have h4:=mul_le_mul hμq hA' hA hw.le
 have h5:=L40a_m228 hW (by decide:2≤6)
 linarith only[h3,h4,h5]
lemma L40a_m245 {A B:ℕ} {P Q T F:Fam n} {E:Block n→Fam n}
  (U:Block n) (hu:U∈L40a_m221 A T F (L40a_m220 B P Q∪L40a_m233 B P Q) E):
   (pairs U∩F).card≤1∨(U.card=A∧
    ∃Y∈P∪Q,Y.card=B∧Y⊆U∧pairs U∩F=pairs Y):=by
  rcases (mf.mp hu).2.2 with h | ⟨h,Y,hy,hs,he⟩
  ·exact Or.inl h
  rcases mu.mp hy with hy | hy
  ·obtain ⟨hy,hb,_⟩:=mf.mp hy
   exact Or.inr ⟨h,Y,mu.mpr (Or.inl hy),hb,hs,he⟩
  ·obtain ⟨hy,hb,_⟩:=mf.mp hy
   exact Or.inr ⟨h,Y,mu.mpr (Or.inr hy),hb,hs,he⟩
lemma L40a_m76 (R U:Block n) (hu:U⊆R) (s:ℕ) (hs:U.card≤ s):
  ((R.powersetCard s).filter (fun V=>U⊆V)).card=
   (R.card-U.card).choose (s-U.card):=by
 have he:(R.card-U.card).choose (s-U.card)=
   ((R\U).powersetCard (s-U.card)).card:=by
  rw[cpc,card_sdiff_of_subset hu]
 rw[he]
 apply card_bij (fun V _=>V\U)
 ·intro V hV
  obtain ⟨h1,h₂⟩:=mf.mp hV
  obtain ⟨hv,hs'⟩:=mc.mp h1
  exact mc.mpr ⟨sdiff_subset_sdiff_left _ hv,
   by rw[card_sdiff_of_subset h₂,hs']⟩
 ·intro V hV W hW h
  calc
   V=V\U∪U:=(sdiff_union_of_subset (mf.mp hV).2).symm
   _=W:=by rw[h,sdiff_union_of_subset (mf.mp hW).2]
 intro W hW
 obtain ⟨hw,hc⟩:=mc.mp hW
 have hd:Disjoint U W:=
  Finset.disjoint_left.mpr fun a h1 h₂=>(msd.mp (hw h₂)).2 h1
 refine ⟨U∪W,mf.mpr ⟨mc.mpr ⟨
  union_subset hu (hw.trans sdiff_subset),?_⟩,subset_union_left⟩,?_⟩
 ·rw[card_union_of_disjoint hd,hc,Nat.add_sub_of_le hs]
 ext a
 have hx:a∈W→ a∉U:=fun h'=>(msd.mp (hw h')).2
 simp only[msd,mu]
 tauto
lemma L40a_m77 (R:Block n) (s:ℕ) (F:Fam n)
  (hF:F⊆pairs R) (hs:2≤ s):
  (∑U∈R.powersetCard s,((pairs U∩F).card:ℝ))*d R.card=
   (R.card.choose s:ℝ)*d s*F.card:=by
 have hx (U:Block n):
   ((pairs U∩F).card:ℝ)=∑e∈F,if e⊆U then (1:ℝ) else 0:=by
  rw[←sum_filter]
  have he:pairs U∩F=F.filter (fun e=> e⊆U):=by
   ext e
   have hh:e∈F→ e.card=2:=
    fun h=>(mc.mp (hF h)).2
   simp only[mi,pairs,mc,mf]
   tauto
  simp[he]
 simp only[hx]
 rw[sum_comm,sum_mul]
 have he (e:Block n) (h:e∈F):
   (∑U∈R.powersetCard s,if e⊆U then (1:ℝ) else 0)*d R.card=
    (R.card.choose s:ℝ)*d s:=by
  obtain ⟨h1,h₂⟩:=mc.mp (hF h)
  rw[←sum_filter,sum_const,nsmul_eq_mul,mul_one,
   L40a_m76 R e h1 s (by omega),h₂]
  unfold d
  rw[mul_comm]
  exact_mod_cast (Nat.choose_mul (n:=R.card) hs).symm
 rw[sum_congr rfl he,sum_const,nsmul_eq_mul,mul_comm]
lemma L40a_m78 (m j:ℕ) (hj:j≤4) (hn:100≤(n:ℝ))
  (hm:(n:ℝ)≤2*m):(n:ℝ)^j≤(m.choose j:ℝ)*16^j:=by
 induction j with
 | zero=> simp
 | succ j ih=>
  have hj':j≤3:=Nat.le_of_succ_le_succ hj
  have hj1:(j:ℝ)≤3:=mod_cast hj'
  have hmn:(j:ℝ)≤ m:=by linarith only[hn,hm,hj1]
  have hjm:j≤ m:=mod_cast hmn
  have h0:(n:ℝ)≤4*((m:ℝ)-j):=by linarith only[hn,hm,hj1]
  have he:(m.choose j:ℝ)*((m:ℝ)-j)=(m.choose (j+1):ℝ)*(j+1:ℝ):=by
   rw[←Nat.cast_sub hjm]
   exact_mod_cast (Nat.choose_succ_right_eq m j).symm
  have h1:=L40a_m226 h0 (by positivity:0≤(m.choose j:ℝ))
  have h₂:=L40a_m226 hj1 (by positivity:0≤(m.choose (j+1):ℝ))
  have h3:(m.choose j:ℝ)*n≤(m.choose (j+1):ℝ)*16:=by linarith only[h1,h₂,he]
  rw[pow_succ,pow_succ]
  linarith only[L40a_m225 (ih (Nat.le_of_succ_le hj)) (Nat.cast_nonneg (α:=ℝ) n),
   L40a_m225 h3 (by positivity:(0:ℝ)≤16^j)]
lemma L40a_m79 (R U:Block n) (s j:ℕ)
  (hj:U.card=j) (hj':j≤4) (hs:j≤ s)
  (hn:100≤(n:ℝ)) (hm:(n:ℝ)≤2*R.card)
  (W:ℝ) (hW:16≤W) (ht:(s:ℝ)≤W):
  (∑V∈R.powersetCard s,if U⊆V then (1:ℝ) else 0)≤
   (R.card.choose s:ℝ)*W^(2*j)/(n:ℝ)^j:=by
 have hp:=L40a_m211 hn
 have hw:0<W:=lt_of_lt_of_le (by positivity:(0:ℝ)<16) hW
 by_cases hu:U⊆R
 ·rw[←sum_filter,sum_const,nsmul_eq_mul,mul_one,
   L40a_m76 R U hu s (by omega),hj]
  have h1:(s.choose j:ℝ)≤W^j:=
   (show (s.choose j:ℝ)≤(s:ℝ)^j by exact_mod_cast Nat.choose_le_pow s j).trans
    (pow_le_pow_left₀ (by positivity) ht j)
  have h₂:(R.card.choose j:ℝ)*((R.card-j).choose (s-j):ℝ)=
    (R.card.choose s:ℝ)*(s.choose j:ℝ):=by
   exact_mod_cast (Nat.choose_mul (n:=R.card) hs).symm
  rw[le_div_iff₀ (by positivity),pow_mul',sq]
  calc
   _≤((R.card-j).choose (s-j):ℝ)*((R.card.choose j:ℝ)*16^j):=
    L40a_m226 (L40a_m78 R.card j hj' hn hm) (by positivity)
   _=(R.card.choose s:ℝ)*((s.choose j:ℝ)*16^j):=by
    rw[←mul_assoc,mul_comm _ (R.card.choose j:ℝ),h₂,mul_assoc]
   _≤_:=L40a_m226
    (mul_le_mul h1 (pow_le_pow_left₀ (by norm_num) hW _) (by positivity)
     (by positivity)) (by positivity)
 have h0:(∑V∈R.powersetCard s,if U⊆V then (1:ℝ) else 0)=0:=by
  apply sum_eq_zero
  intro V hV
  exact if_neg (fun h=> hu (h.trans (mc.mp hV).1))
 rw[h0]
 positivity
lemma L40a_m80 (e g:Block n) (he:e.card=2) (hg:g.card=2)
  (h:g≠e):(e∪g).card=3∨Disjoint e g∧(e∪g).card=4:=by
 by_cases hd:Disjoint e g
 ·exact Or.inr ⟨hd,by rw[card_union_of_disjoint hd,he,hg]⟩
 have hc:=card_union_add_card_inter e g
 have hp:0<(e∩g).card:=card_pos.mpr (by
  obtain ⟨a,ha,hb⟩:=not_disjoint_iff.mp hd
  exact ⟨a,mi.mpr ⟨ha,hb⟩⟩)
 have hl:(e∩g).card≤1:=by
  by_contra hn
  have h1:=card_sdiff_add_card_inter e g
  have h₂:=card_sdiff_add_card_inter g e
  rw[show g∩e=e∩g by ext; simp[and_comm]] at h₂
  have h3:=sdiff_eq_empty_iff_subset.mp
   (card_eq_zero.mp (show (e\g).card=0 by omega))
  have h4:=sdiff_eq_empty_iff_subset.mp
   (card_eq_zero.mp (show (g\e).card=0 by omega))
  apply h
  ext a
  exact ⟨fun h'=> h4 h',fun h'=> h3 h'⟩
 exact Or.inl (by omega)
lemma L40a_m81 (F:Fam n) (U:Block n) (hf:∀e∈F,e.card=2):
  let r:=((pairs U∩F).card:ℝ)
  r*(r-1)=
   ∑e∈F,∑g∈F,if g≠e∧e∪g⊆U then (1:ℝ) else 0:=by
 intro r
 let z:=fun e:Block n=> if e⊆U then (1:ℝ) else 0
 have hr:r=∑e∈F,z e:=by
  unfold r z
  rw[←sum_filter]
  have he:pairs U∩F=F.filter (fun e=> e⊆U):=by
   ext e
   have hh:=hf e
   simp only[mi,pairs,mc,mf]
   tauto
  simp[he]
 have h1 (e g:Block n):
   (if g≠e∧e∪g⊆U then (1:ℝ) else 0)=
   z e*z g - (if g=e then z g else 0):=by
  by_cases he:g=e
  ·subst g
   unfold z
   by_cases hh:e⊆U<;> simp[hh]
  unfold z
  by_cases hh:e⊆U<;> by_cases hh':g⊆U<;>
   simp[he,union_subset_iff,hh,hh']
 have h₂ (e:Block n) (he:e∈F):
   (∑g∈F,if g≠e∧e∪g⊆U then (1:ℝ) else 0)=z e*(r-1):=by
  simp only[h1,sum_sub_distrib,←mul_sum,←hr]
  simp[he,mul_sub]
 rw[sum_congr rfl h₂,←sum_mul,←hr]
lemma L40a_m82 (R:Block n) (F:Fam n) (s:ℕ)
  (hn:100≤(n:ℝ)) (hm:(n:ℝ)≤2*R.card)
  (W:ℝ) (hW:16≤W) (hs:4≤ s) (ht:(s:ℝ)≤W)
  (hf:F⊆pairs R) (hf':(F.card:ℝ)≤ n*W)
  (hd:∀a,((F.filter (fun e=> a∈e)).card:ℝ)≤W^2):
  let r:=fun U=>((pairs U∩F).card:ℝ)
  ∀z:ℝ,0≤ z→(F.card:ℝ)*z≤ n*W→
   (∑U∈R.powersetCard s,r U*(r U-1))*z≤
   (R.card.choose s:ℝ)*W^12/(n:ℝ)^2:=by
 intro r z hz hFz
 let K:=R.powersetCard s
 let C:=(R.card.choose s:ℝ)
 let v:=fun i:ℕ=>C*W^(2*i)/(n:ℝ)^i
 have hp:=L40a_m211 hn
 have hc:0≤C:=by unfold C; positivity
 have hw:0<W:=lt_of_lt_of_le (by positivity:(0:ℝ)<16) hW
 have hv (i:ℕ):0≤ v i:=by unfold v; positivity
 have he (e:Block n) (h:e∈F):e.card=2:=
  (mc.mp (hf h)).2
 have hee (a:Fin n):(∑_e∈F with a∈_e,(1:ℝ))≤W^2:=by
  simpa using hd a
 let x:=fun e g U:Block n=> if g≠e∧e∪g⊆U then (1:ℝ) else 0
 have hrow (e:Block n) (he':e∈F):
   (∑U∈K,∑g∈F,x e g U)≤2*W^2*v 3+(n:ℝ)*W*v 4:=by
  have hl:((F.filter fun g=>¬Disjoint e g).card:ℝ)≤2*W^2:=by
   have h1:=L40a_m71 F (fun g=> g) (fun _=>1) (fun _ _=> zero_le_one)
    (W^2) hee e
   simpa [he e he'] using h1
  have h₂:=add_le_add (L40a_m225 hl (hv 3))
   (L40a_m225 hf' (hv 4))
  rw[sum_comm]
  refine le_trans ?_ h₂
  rw[←nsmul_eq_mul,←nsmul_eq_mul,←sum_const,←sum_const,
   sum_filter,←sum_add_distrib]
  apply sls
  intro g hg
  by_cases heg:g=e
  ·have h3:(∑U∈K,x e g U)=0:=by simp[x,heg]
   rw[h3]
   split<;> linarith only[hv 3,hv 4]
  have h3:(∑U∈K,x e g U)=
    ∑U∈K,if e∪g⊆U then (1:ℝ) else 0:=by simp[x,heg]
  rw[h3]
  rcases L40a_m80 e g (he _ he') (he _ hg) heg with h | ⟨_,h⟩
  ·have hnd:¬Disjoint e g:=by
    intro hh
    rw[card_union_of_disjoint hh,he _ he',he _ hg] at h
    omega
   rw[if_pos hnd]
   exact (L40a_m79 R _ s 3 h (by decide) (by omega) hn hm W hW ht).trans
    (le_add_of_nonneg_right (hv 4))
  refine (L40a_m79 R _ s 4 h le_rfl hs hn hm W hW ht).trans ?_
  exact le_add_of_nonneg_left (by split; exact hv 3; exact le_rfl)
 have h4:(∑U∈K,r U*(r U-1))=
   ∑e∈F,∑U∈K,∑g∈F,x e g U:=by
  rw[sum_comm (s:=F)]
  exact sum_congr rfl fun U _=>L40a_m81 F U he
 rw[h4]
 refine (L40a_m225 (sls hrow) hz).trans ?_
 rw[sum_const,nsmul_eq_mul,mul_assoc,mul_comm _ z,←mul_assoc]
 have h5:0≤2*W^2*v 3+(n:ℝ)*W*v 4:=by
  have hv3:=hv 3
  have hv4:=hv 4
  positivity
 refine (L40a_m225 hFz h5).trans ?_
 change (n:ℝ)*W*(2*W^2*v 3+(n:ℝ)*W*v 4)≤C*W^12/(n:ℝ)^2
 have h6:2*W^9+W^10≤W^12:=by
  have h1:=L40a_m225 hW (show 0≤W^9 by positivity)
  have h₂:=L40a_m225 hW (show 0≤W^10 by positivity)
  have h3:=L40a_m225 hW (show 0≤W^11 by positivity)
  linarith only[h1,h₂,h3,show 0≤W^9 by positivity]
 calc
  _=C*(2*W^9+W^10)/(n:ℝ)^2:=by
   unfold v
   field_simp
   ring
  _≤_:=L40a_m227 (L40a_m226 h6 hc) (by positivity)
lemma L40a_m83 (D r:ℕ) (_hr:r≤D) (hd:1≤D) (p h:ℝ)
  (ht:|h|≤1/4) (hm:(D:ℝ)*|h|≤1/2)
  (hp:p=exp h/(exp h+1)):
  let z:=if r≤1 then p^(D-r) else 0
  let d:=(D:ℝ)
  let y:=(r:ℝ)
  |(2:ℝ)^D*z - (1+y+d*h/2)|≤
   6*d^2*h^2+4*d*|h| *y+3*y*(y-1):=by
 intro z d y
 have hd':1≤ d:=by unfold d; exact_mod_cast hd
 have h0:0≤ d:=by linarith only[hd']
 change d*|h|≤1/2 at hm
 have h1:=L40a_m226 (le_abs_self h) h0
 have h₂:=L40a_m226 (neg_le_abs h) h0
 have h3:0≤ d^2*h^2:=by positivity
 by_cases hh:r≤1
 ·unfold z
  rw[if_pos hh]
  by_cases h':r=0
  ·have hx:y=0:=by unfold y; simp[h']
   rw[hx,h']
   simp only[Nat.sub_zero D,←mul_pow]
   have hx':|(2*p)^D-1-d*h/2|≤(d^2+2*d)*h^2:=by
    rw[hp]
    exact (L40a_m39 h ht D hm).2.2
   have hh':d^2+2*d≤6*d^2:=by nlinarith only[hd']
   rw[abs_le] at hx' ⊢
   constructor<;> linarith only[hx',L40a_m225 hh' (sq_nonneg h)]
  have hr1:r=1:=by omega
  have hy:y=1:=by unfold y; simp[hr1]
  have hd1:((D-1:ℕ):ℝ)=d-1:=by rw[Nat.cast_sub hd,Nat.cast_one]
  have hlow:(↑(D-1:ℕ):ℝ)*|h|≤1/2:=by
   rw[hd1]
   linarith only[hm,abs_nonneg h]
  have h4:|(2*p)^(D-1)-1-(d-1)*h/2|≤((d-1)^2+2*(d-1))*h^2:=by
   rw[hp,←hd1]
   exact (L40a_m39 h ht (D-1) hlow).2.2
  have he:(2:ℝ)^D*p^(D-r)=2*(2*p)^(D-1):=by
   have he':(2:ℝ)^D=(2:ℝ)^(D-1)*2:=by rw[←pow_succ,Nat.sub_add_cancel hd]
   rw[he',hr1,mul_pow]
   ring
  have h5:0≤ d*|h|-|h|:=by
   linarith only[L40a_m225 hd' (abs_nonneg h)]
  rw[he,hy]
  rw[abs_le] at h4 ⊢
  constructor<;> linarith only[h1,h₂,h3,h4,h5,sq_nonneg h,abs_nonneg h,
   le_abs_self h,neg_le_abs h]
 have hy:2≤ y:=by unfold y; exact_mod_cast (show 2≤ r by omega)
 have h4:0≤ d*|h| *y:=by positivity
 have h5:1+y+1/4≤3*y*(y-1):=by nlinarith only[hy]
 unfold z
 rw[if_neg hh,mul_zero,abs_le]
 constructor<;> linarith only[hy,h1,h₂,h3,h4,h5,hm]
lemma L40a_m84 {α:Type} (J:Finset α) (z r:α→ℝ)
  (a b c d f K:ℝ) (hd:0≤ d)
  (hr:(∑i∈J,r i)=J.card*f)
  (hr':(∑i∈J,r i*(r i-1))≤J.card*K)
  (hz:∀i∈J,|z i - (a+r i)|≤ b+c*r i+d*(r i*(r i-1))):
  |(∑i∈J,z i) - J.card*(a+f)|≤J.card*(b+c*f+d*K):=by
 have h1:=sls (s:=J) (fun i hi=>(abs_le.mp (hz i hi)).1)
 have h₂:=sls (s:=J) (fun i hi=>(abs_le.mp (hz i hi)).2)
 have h3:(∑i∈J,-(b+c*r i+d*(r i*(r i-1))))=
   (-1)*∑i∈J,(b+c*r i+d*(r i*(r i-1))):=by
  rw[mul_sum]
  exact sum_congr rfl fun i _=> by ring
 rw[h3] at h1
 simp only[sum_sub_distrib,sum_add_distrib,sum_const,
  nsmul_eq_mul,←mul_sum,hr] at h1 h₂
 rw[abs_le]
 constructor<;> linarith only[h1,h₂,L40a_m226 hr' hd]
lemma L40a_m85 (R:Block n) (s:ℕ) (F:Fam n)
  (hn:100≤(n:ℝ)) (hm:(n:ℝ)≤2*R.card)
  (W:ℝ) (hW:16≤W) (hs:4≤ s) (ht:(s:ℝ)≤W)
  (hf:F⊆pairs R) (hf':(F.card:ℝ)≤ n*W)
  (hd:∀a,((F.filter (fun e=> a∈e)).card:ℝ)≤W^2)
  (h:ℝ) (hh:|h|≤1/4) (hh':d s*|h|≤1/2):
  let p:=exp h/(exp h+1)
  let f:=d s*F.card/d R.card
  let z:=fun U=> if (pairs U∩F).card≤1 then p^(pairs U\F).card else 0
  |(∑U∈R.powersetCard s,z U) - nu R.card s*(1+d s*h/2+f)|≤
   nu R.card s*(6*(d s)^2*h^2+4*d s*|h| *f+3*(W^12/(n:ℝ)^2)):=by
 intro p f z
 let J:=R.powersetCard s
 let r:=fun U=>((pairs U∩F).card:ℝ)
 have hJ:(J.card:ℝ)=R.card.choose s:=by rw[show J.card=_ from cpc s R]
 have hr:(∑U∈J,r U)=J.card*f:=by
  have hR:2≤R.card:=by
   exact_mod_cast (by linarith only[hm,hn]:(2:ℝ)≤R.card)
  have hp:0< d R.card:=Nat.cast_pos.mpr (Nat.choose_pos hR)
  unfold f
  symm
  rw[←mul_div_assoc,div_eq_iff hp.ne',hJ]
  have he:(∑U∈J,r U)*d R.card=(R.card.choose s:ℝ)*d s*F.card:=
   L40a_m77 R s F hf (L40a_m249 hs)
  rw[he,mul_assoc]
 have hr':(∑U∈J,r U*(r U-1))≤J.card*(W^12/(n:ℝ)^2):=by
  rw[←mul_div_assoc,hJ]
  simpa only[mul_one] using
   L40a_m82 R F s hn hm W hW hs ht hf hf' hd 1 zero_le_one (by rwa [mul_one])
 have ht' (U:Block n) (hU:U∈J):
   |(2:ℝ)^(s.choose 2)*z U - (1+d s*h/2+r U)|≤
    6*(d s)^2*h^2+4*d s*|h| *r U+3*(r U*(r U-1)):=by
  have hc:=card_sdiff_add_card_inter (pairs U) F
  have h1:(pairs U).card=s.choose 2:=by
   rw[pairs,cpc,(mc.mp hU).2]
  have h₂:(pairs U∩F).card≤ s.choose 2:=by omega
  have h3:1≤ s.choose 2:=Nat.choose_pos (L40a_m249 hs)
  have hb:=L40a_m83 (s.choose 2) (pairs U∩F).card h₂ h3 p h hh hh' rfl
  have h4:(pairs U\F).card=s.choose 2 - (pairs U∩F).card:=by omega
  unfold z
  rw[h4,show 1+d s*h/2+r U=1+r U+d s*h/2 by ring,
   ←mul_assoc (3:ℝ) (r U)]
  exact hb
 have h0:=L40a_m84 J (fun U=>(2:ℝ)^(s.choose 2)*z U) r (1+d s*h/2)
  (6*(d s)^2*h^2) (4*d s*|h|) 3 f (W^12/(n:ℝ)^2) (by norm_num) hr hr' ht'
 rw[←mul_sum,hJ] at h0
 let w:=(2:ℝ)^(s.choose 2)
 have hw:0< w:=by unfold w; positivity
 have hnu:nu R.card s=(R.card.choose s:ℝ)/w:=by
  unfold nu w d
  rw[rpow_neg L40a_m229,rpow_natCast,div_eq_mul_inv]
 rw[hnu]
 apply le_of_mul_le_mul_left _ hw
 rw[←abs_of_pos hw,←abs_mul,abs_of_pos hw,mul_sub,←mul_assoc,
  mul_div_cancel₀ _ hw.ne',←mul_assoc,mul_div_cancel₀ _ hw.ne']
 exact h0
lemma L40a_m87 (H P Q:Fam n) (A:ℕ)
  (hH:regular n A H) (hp:disj P) (hq:disj Q)
  (hp':∀U∈P,U.card≤A-1) (hq':∀U∈Q,U.card≤A-1)
  (a:Fin n):
  ((inside (H∪(P∪Q))).filter (fun e=> a∈e)).card≤1102*A:=by
 let J:=H∪(P∪Q)
 let L1:=fun T:Fam n=>T.filter (fun U=> a∈U)
 have hH0:(L1 H).card≤1100:=by
  by_cases h:(L1 H).Nonempty
  ·obtain ⟨U,hU⟩:=h
   obtain ⟨hu,hau⟩:=mf.mp hU
   have hsub:L1 H⊆component H U:=by
    intro V hV
    obtain ⟨hv,hav⟩:=mf.mp hV
    exact mf.mpr ⟨hv,Relation.ReflTransGen.single
     ⟨hu,hv,not_disjoint_iff.mpr ⟨a,hau,hav⟩⟩⟩
   exact (clc hsub).trans (hH.2.1 U hu).2
  simp[not_nonempty_iff_eq_empty.mp h]
 have h0 (T:Fam n) (hT:disj T):(L1 T).card≤1:=by
  apply card_le_one.mpr
  intro U hU V hV
  obtain ⟨hu,ha⟩:=mf.mp hU
  obtain ⟨hv,hb⟩:=mf.mp hV
  by_contra hne
  exact Finset.disjoint_left.mp (hT hu hv hne) ha hb
 have hc:(L1 J).card≤1102:=by
  have he:L1 J=L1 H∪(L1 P∪L1 Q):=by simp only[L1,J,filter_union]
  rw[he]
  have h1:=card_union_le (L1 P) (L1 Q)
  have h₂:=card_union_le (L1 H) (L1 P∪L1 Q)
  have h3:=h0 P hp
  have h4:=h0 Q hq
  omega
 let X:=fun U:Block n=>U.image (fun b=>({a,b}:Block n))
 have hsub:(inside J).filter (fun e=> a∈e)⊆(L1 J).biUnion X:=by
  intro e he
  obtain ⟨he1,he2⟩:=mf.mp he
  obtain ⟨U,hU,hu⟩:=mbu.mp he1
  obtain ⟨hm,hc⟩:=mc.mp hu
  refine mbu.mpr ⟨U,mf.mpr ⟨hU,hm he2⟩,?_⟩
  obtain ⟨b,c,hbc,rfl⟩:=card_eq_two.mp hc
  simp only[Finset.mem_insert,Finset.mem_singleton] at he2
  rcases he2 with rfl | rfl
  ·exact mem_image.mpr ⟨c,hm (by simp),rfl⟩
  exact mem_image.mpr ⟨b,hm (by simp),by ext i; simp[or_comm]⟩
 refine (clc hsub).trans (card_biUnion_le.trans ?_)
 calc
  _≤∑_U∈L1 J,A:=by
   apply sls
   intro U hU
   refine card_image_le.trans ?_
   rcases mu.mp (mf.mp hU).1 with h | h
   ·exact (hH.2.1 _ h).1.le
   rcases mu.mp h with h | h
   ·exact (hp' _ h).trans (Nat.sub_le A 1)
   exact (hq' _ h).trans (Nat.sub_le A 1)
  _=(L1 J).card*A:=by simp
  _≤_:=Nat.mul_le_mul_right _ hc
lemma L40a_m88 (H:Fam n) (A:ℕ) (h:regular n A H):
  let m:=(leftV H).card
  m≤ n∧(n:ℝ)-m≤2*nu n A*A:=by
 intro m
 have h1:(unionV H).card≤ n:=by
  simpa using clc (subset_univ (unionV H))
 have h₂:m=n - (unionV H).card:=by
  unfold m leftV
  rw[card_sdiff_of_subset (subset_univ _),
   card_univ,Fintype.card_fin]
 have h3:(unionV H).card≤H.card*A:=by
  refine card_biUnion_le.trans ?_
  have he:(∑U∈H,(id U).card)=∑_U∈H,A:=
   sum_congr rfl fun _ hU=>(h.2.1 _ hU).1
  rw[he]
  simp
 refine ⟨by omega,?_⟩
 rw[h₂,Nat.cast_sub h1]
 have h4:((unionV H).card:ℝ)≤H.card*(A:ℝ):=mod_cast h3
 linarith only[h4,L40a_m225 h.1 (Nat.cast_nonneg (α:=ℝ) A)]
lemma L40a_m89 (R:Block n) (F:Fam n) (hf:F⊆pairs univ)
  (W:ℝ) (hd:∀a,((F.filter (fun e=> a∈e)).card:ℝ)≤W^2):
  let X:=F∩pairs R
  X⊆pairs R∧X.card≤F.card∧
  (F.card:ℝ)-X.card≤((n:ℝ)-R.card)*W^2∧
  (∀a,((X.filter (fun e=> a∈e)).card:ℝ)≤W^2)∧
  ∀U⊆R,pairs U∩X=pairs U∩F∧pairs U\X=pairs U\F:=by
 intro X
 have hx:X⊆F:=inter_subset_left
 refine ⟨inter_subset_right,clc hx,?_,?_,?_⟩
 ·let V:=univ\R
  let L1:=fun a=>F.filter (fun e=> a∈e)
  have h1:F\X⊆V.biUnion L1:=by
   intro e he
   obtain ⟨he,h'⟩:=msd.mp he
   have hc:=(mc.mp (hf he)).2
   have ht:¬e⊆R:=fun h=>
    h' (mi.mpr ⟨he,mc.mpr ⟨h,hc⟩⟩)
   rw[Finset.subset_iff] at ht
   push Not at ht
   obtain ⟨a,ha,ha'⟩:=ht
   exact mbu.mpr ⟨a,msd.mpr ⟨mem_univ _,ha'⟩,
    mf.mpr ⟨he,ha⟩⟩
  have hc:(V.card:ℝ)=(n:ℝ)-R.card:=by
   unfold V
   rw[card_sdiff_of_subset (subset_univ _),
    Nat.cast_sub (clc (subset_univ _)),card_univ,
    Fintype.card_fin]
  have h₂:((F\X).card:ℝ)≤∑a∈V,((L1 a).card:ℝ):=by
   exact_mod_cast (clc h1).trans card_biUnion_le
  rw[card_sdiff_of_subset hx,Nat.cast_sub (clc hx)] at h₂
  refine h₂.trans ?_
  have h3:=sls (s:=V) (fun a _=> hd a)
  rwa [sum_const,nsmul_eq_mul,hc] at h3
 ·intro a
  refine le_trans (Nat.cast_le.mpr (clc ?_)) (hd a)
  intro e he
  obtain ⟨h,h'⟩:=mf.mp he
  exact mf.mpr ⟨hx h,h'⟩
 intro U hu
 have hm (e:Block n) (he:e∈pairs U):e∈pairs R:=by
  obtain ⟨he',hc⟩:=mc.mp he
  exact mc.mpr ⟨he'.trans hu,hc⟩
 constructor<;> ext e<;> have hh:=hm e<;>
  simp only[X,mi,msd]<;> tauto
lemma L40a_m90 (m:ℕ) (hm:1≤ m):
  2*d m=(m:ℝ)*((m:ℝ)-1):=by
 have h:2*m.choose 2=m*(m-1):=by
  simpa [mul_comm] using Nat.choose_succ_right_eq m 1
 have h1:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by rw[Nat.cast_sub hm,Nat.cast_one]
 rw[←h1]
 unfold d
 exact_mod_cast h
lemma L40a_m91 (m:ℕ) (hn:100≤(n:ℝ))
  (hm:(n:ℝ)≤2*m) (hm':m≤ n):
  (n:ℝ)^2/16≤ d m∧d m≤ d n∧d n - d m≤(n:ℝ)*(n-m:ℝ):=by
 have h1:(1:ℝ)≤ m:=by linarith only[hn,hm]
 have h₂:(1:ℝ)≤ n:=L40a_m234 hn
 have h3:(m:ℝ)≤ n:=mod_cast hm'
 have hd:=L40a_m90 m (by exact_mod_cast h1)
 have hd':=L40a_m90 n (by exact_mod_cast h₂)
 refine ⟨?_,Nat.cast_le.mpr (Nat.choose_le_choose 2 hm'),?_⟩
 ·have h4:(n:ℝ)/2≤ m:=by linarith only[hm]
  have h5:(n:ℝ)/4≤(m:ℝ)-1:=by linarith only[hn,hm]
  linarith only[hd,mul_le_mul h4 h5 (by positivity) (by positivity)]
 linarith only[hd,hd',sq_nonneg ((n:ℝ)-m),h3]
lemma L40a_m92 (n m N M f g d W μ:ℝ) (hn:0< n) (hw:1000≤W)
  (hm:m≤ n) (hμ:0≤μ) (hm':n-m≤2*μ*W)
  (hN:n^2/4≤N) (hM:n^2/16≤M) (hmn:M≤N) (hMN:N-M≤ n*(n-m))
  (hg:0≤ g) (hf:g≤ f) (hf':f≤ n*W) (hgf:f-g≤(n-m)*W^2)
  (hd:0≤ d) (hd':d≤W):
  |d*g/M - d*f/N|≤W^5*μ/n^2:=by
 have hw0:=L40a_m212 hw
 have hn2:0< n^2:=by positivity
 have hp:0<N:=by linarith only[hn2,hN]
 have hp':0<M:=by linarith only[hn2,hM]
 have hf0:=hg.trans hf
 have hl:0≤ n-m:=sub_nonneg.mpr hm
 have h1:d*f/N*(N-M)≤4*W^2*(n-m):=by
  rw[div_mul_eq_mul_div,div_le_iff₀ hp]
  have h₂:=mul_le_mul (mul_le_mul hd' hf' hf0 hw0.le) hMN
   (sub_nonneg.mpr hmn) (by positivity)
  linarith only[h₂,L40a_m226 hN (show 0≤W^2*(n-m) by positivity)]
 have h₂:0≤ d*f/N*(N-M):=
  mul_nonneg (by positivity) (sub_nonneg.mpr hmn)
 have h3:0≤ d*(f-g):=mul_nonneg hd (sub_nonneg.mpr hf)
 have h4:=mul_le_mul hd' hgf (sub_nonneg.mpr hf) hw0.le
 have h5:W^3*(n-m)+4*W^2*(n-m)≤W^5*μ/n^2*M:=by
  have h6:=L40a_m226 hm' (show 0≤W^3+4*W^2 by positivity)
  have h7:=L40a_m225 hw (show 0≤W^3*μ by positivity)
  have h8:=L40a_m225 hw (show 0≤W^4*μ by positivity)
  have h9:=L40a_m226 hM (show 0≤W^5*μ/n^2 by positivity)
  rw[show W^5*μ/n^2*(n^2/16)=W^5*μ/16 by field_simp] at h9
  linarith only[h6,h7,h8,h9,show 0≤W^3*μ by positivity]
 have he:(d*g/M - d*f/N)*M=d*f/N*(N-M) - d*(f-g):=by
  field_simp
  ring
 have h6:0≤W^3*(n-m):=by positivity
 have h7:0≤W^2*(n-m):=by positivity
 rw[abs_le]
 constructor<;> apply le_of_mul_le_mul_right _ hp'<;>
  linarith only[h1,h₂,h3,h4,h5,he,h6,h7]
lemma L40a_m93 (n M f d h W:ℝ)
  (hn:0< n) (hw:1000≤W) (hM:n^2/16≤M)
  (hf:0≤ f) (hf':f≤ n*W) (hd:0≤ d) (hd':d≤W)
  (hh:|h|≤W/n):
  let y:=d*f/M
  |d*h/2+y|≤W^3/n∧
  6*d^2*h^2+4*d*|h| *y+3*(W^12/n^2)≤W^13/n^2:=by
 intro y
 have hw0:=L40a_m212 hw
 have hw1:=L40a_m213 hw
 have hp:0<M:=by linarith only[hM,show 0< n^2 by positivity]
 have hy:0≤ y:=by unfold y; positivity
 have hy':y≤16*W^2/n:=by
  calc
   _≤W*(n*W)/(n^2/16):=by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hM).trans ?_
    exact L40a_m227 (mul_le_mul hd' hf' hf hw0.le) (by positivity)
   _=_:=by field_simp
 have hx:d*|h|≤W^2/n:=by
  have h1:=mul_le_mul hd' hh (abs_nonneg h) hw0.le
  rwa [←mul_div_assoc,←sq] at h1
 constructor
 ·have h1:=L40a_m226 (le_abs_self h) hd
  have h₂:=L40a_m226 (neg_le_abs h) hd
  have h3:17*(W^2/n)≤W^3/n:=by
   rw[←mul_div_assoc]
   exact L40a_m227
    (by linarith only[L40a_m225 hw (sq_nonneg W),sq_nonneg W]) hn.le
  rw[mul_div_assoc] at hy'
  rw[abs_le]
  constructor<;> linarith only[h1,h₂,h3,hx,hy,hy']
 have h1:=pow_le_pow_left₀ (mul_nonneg hd (abs_nonneg h)) hx 2
 rw[mul_pow,sq_abs,div_pow,←pow_mul] at h1
 have h₂:=mul_le_mul hx hy' hy (by positivity)
 rw[div_mul_div_comm,←sq n] at h₂
 have h3:6*(W^4/n^2)+4*(W^2*(16*W^2)/n^2)+3*(W^12/n^2)≤W^13/n^2:=by
  rw[←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,←add_div,←add_div]
  apply L40a_m227 _ (by positivity)
  have htt:=L40a_m228 hw1 (by decide:4≤12)
  linarith only[htt,L40a_m225 hw (show 0≤W^12 by positivity),
   show 0≤W^12 by positivity]
 linarith only[h1,h₂,h3]
lemma L40a_m94 (μ W n u z a:ℝ)
  (hn:1≤ n) (hw:1000≤W) (hm:0≤μ) (hm':μ≤ u*n)
  (ha:|a|≤W^3/n)
  (hz:|z - μ*(1+a)|≤μ*(W^13/n^2)):
  |z-μ|≤W^14*u:=by
 have hw0:=L40a_m212 hw
 have hw1:=L40a_m213 hw
 have hn0:=zero_lt_one.trans_le hn
 have hy:μ*(W^13/n^2)+μ*(W^3/n)≤W^14*u:=by
  calc
   _≤μ*(W^13/n)+μ*(W^13/n):=by
    apply add_le_add
    ·exact L40a_m226
      (div_le_div_of_nonneg_left (by positivity) hn0 (by nlinarith only[hn])) hm
    exact L40a_m226
     (L40a_m227 (L40a_m228 hw1 (by decide)) hn0.le) hm
   _=μ*(2*W^13/n):=by ring
   _≤(u*n)*(W^14/n):=by
    apply mul_le_mul hm' _ (by positivity) (hm.trans hm')
    apply L40a_m227 _ hn0.le
    linarith only[L40a_m225 hw (by positivity:0≤W^13),
     show 0≤W^13 by positivity]
   _=_:=by field_simp
 have h1:=L40a_m226 ha hm
 rw[abs_le] at hz ⊢
 constructor<;> linarith only[hy,hz,h1,L40a_m226 (le_abs_self a) hm,
  L40a_m226 (neg_le_abs a) hm]
lemma L40a_m95 (q V W n μ u z a b:ℝ)
  (hn:1≤ n) (hw:1000≤W) (hu:1≤ u*n)
  (_hm:0≤μ) (hm':μ≤ u*n)
  (hq:0≤ q) (hq1:q≤1) (hV:0≤V)
  (hv:q*V≤W^2*n) (hqu:q≤W*u) (hq2:q^2*n≤W^2*u)
  (ha:|a|≤W^3/n) (hb:|a-b|≤W^5*μ/n^2)
  (hz:|z - V*(1+a)|≤V*(W^13/n^2)):
  |(1-exp (-q))*z - (q*V - q^2*V/2+q*V*b)|≤W^16*u:=by
 let β:=1-exp (-q)
 obtain ⟨hβ,hβ',hβ2⟩:=L40a_m34 q hq hq1
 change 0≤β at hβ
 change β≤ q at hβ'
 change |β-q+q^2/2|≤ q^3/4 at hβ2
 have hn0:=zero_lt_one.trans_le hn
 have hw0:=L40a_m212 hw
 have hw1:=L40a_m213 hw
 have hu0:0< u:=by
  by_contra! hh
  linarith only[hu,mul_nonpos_of_nonpos_of_nonneg hh hn0.le]
 have hβ3:|β-q|≤ q^2:=by
  rw[abs_le] at hβ2 ⊢
  have h0:=L40a_m226 hq1 (sq_nonneg q)
  constructor<;> linarith only[hβ2,h0,sq_nonneg q]
 have h0:|β*(z-V*(1+a))|≤W^15*u:=by
  rw[abs_mul,abs_of_nonneg hβ]
  calc
   _≤ q*(V*(W^13/n^2)):=mul_le_mul hβ' hz (abs_nonneg _) hq
   _=q*V*(W^13/n^2):=by ring
   _≤W^2*n*(W^13/n^2):=L40a_m225 hv (by positivity)
   _=W^15*(1/n):=by field_simp
   _≤_:=L40a_m226 ((div_le_iff₀ hn0).mpr hu) (by positivity)
 have h1:|(β-q+q^2/2)*V|≤W^4*u:=by
  rw[abs_mul,abs_of_nonneg hV]
  refine (L40a_m225 hβ2 hV).trans ?_
  have ht:=L40a_m225 hv (sq_nonneg q)
  have hu':=L40a_m226 hq2 (sq_nonneg W)
  linarith only[ht,hu',show 0≤W^4*u by positivity]
 have h₂:|(β-q)*V*a|≤W^6*u:=by
  rw[abs_mul,abs_mul,abs_of_nonneg hV]
  calc
   _≤ q^2*V*(W^3/n):=mul_le_mul (L40a_m225 hβ3 hV)
    ha (abs_nonneg _) (by positivity)
   _=q*(q*V)*(W^3/n):=by ring
   _≤W*u*(W^2*n)*(W^3/n):=L40a_m225
    (mul_le_mul hqu hv (by positivity) (by positivity)) (by positivity)
   _=_:=by field_simp
 have h3:|q*V*(a-b)|≤W^7*u:=by
  rw[abs_mul,abs_of_nonneg (mul_nonneg hq hV)]
  calc
   _≤W^2*n*(W^5*μ/n^2):=mul_le_mul hv hb (abs_nonneg _) (by positivity)
   _≤W^2*n*(W^5*(u*n)/n^2):=by gcongr
   _=_:=by field_simp
 have h4:W^15*u+W^4*u+W^6*u+W^7*u≤W^16*u:=by
  rw[←add_mul,←add_mul,←add_mul]
  apply L40a_m225 _ hu0.le
  linarith only[L40a_m228 hw1 (by decide:4≤15),
   L40a_m228 hw1 (by decide:6≤15),L40a_m228 hw1 (by decide:7≤15),
   L40a_m225 hw (show 0≤W^15 by positivity),show 0≤W^15 by positivity]
 change |β*z - (q*V - q^2*V/2+q*V*b)|≤_
 rw[abs_le] at h0 h1 h₂ h3 ⊢
 constructor<;> linarith only[h0,h1,h₂,h3,h4]
lemma L40a_m100 (U W:Block n) (h:pairs U⊆pairs W) (hc:2≤U.card):
  U⊆W:=by
 intro a ha
 have he:∃b∈U,b≠a:=by
  by_contra! hn
  have h1:U.card≤1:=
   card_le_one.mpr fun x hx y hy=>(hn x hx).trans (hn y hy).symm
  omega
 obtain ⟨b,hb,hne⟩:=he
 have h':({a,b}:Block n)⊆U:=
  insert_subset ha (singleton_subset_iff.mpr hb)
 have hp:({a,b}:Block n)∈pairs W:=
  h (mc.mpr ⟨h',card_pair hne.symm⟩)
 exact (mc.mp hp).1 (by simp)
lemma L40a_m101 (U:Block n) (F:Fam n) (B:ℕ)
  (hU:U.card=B)
  (hf:pairs U⊆F) (W:ℝ) (hw:1≤W) (hb:(B:ℝ)≤W)
  (hd:∀a,((F.filter (fun e=> a∈e)).card:ℝ)≤W^2):
  let J:=(univ:Block n).powersetCard (B+1)
  let Z:=J.filter (fun V=>U⊆V∧pairs V∩F=pairs U)
  Z.card≤ n∧(n:ℝ)-Z.card≤2*W^3:=by
 intro J Z
 let K:=J.filter (fun V=>U⊆V)
 let Y:=U.biUnion (fun a=>F.filter (fun e=> a∈e))
 have hk:K.card=n-B:=by
  unfold K J
  rw[L40a_m76 _ U (subset_univ _) _ (by omega),
   card_univ,Fintype.card_fin,hU]
  simp
 have hz:Z⊆K:=by
  intro V hV
  obtain ⟨hV,hu,_⟩:=mf.mp hV
  exact mf.mpr ⟨hV,hu⟩
 have hy:(Y.card:ℝ)≤W^3:=by
  have hc:(Y.card:ℝ)≤∑a∈U,((F.filter fun e=> a∈e).card:ℝ):=by
   unfold Y
   exact_mod_cast card_biUnion_le (s:=U) (t:=fun a=>F.filter (fun e=> a∈e))
  refine hc.trans ((sls (s:=U) (fun a _=> hd a)).trans ?_)
  rw[sum_const,nsmul_eq_mul,hU]
  linarith only[L40a_m225 hb (sq_nonneg W)]
 have hsub:K⊆Z∪Y.image (fun e=>U∪e):=by
  intro V hV
  obtain ⟨hv,hu⟩:=mf.mp hV
  by_cases h:pairs V∩F=pairs U
  ·exact mu.mpr (Or.inl (mf.mpr ⟨hv,hu,h⟩))
  have hh:∃e∈pairs V∩F,e∉pairs U:=by
   by_contra! he
   apply h
   ext e
   refine ⟨fun h'=> he e h',fun h'=> mi.mpr ⟨?_,hf h'⟩⟩
   obtain ⟨he',hc⟩:=mc.mp h'
   exact mc.mpr ⟨he'.trans hu,hc⟩
  obtain ⟨e,he,h'⟩:=hh
  obtain ⟨he,hf'⟩:=mi.mp he
  obtain ⟨heq,a,ha,ha'⟩:=L40a_m67 V U e hu
   (by rw[hU]; exact (mc.mp hv).2) he h'
  have heY:e∈Y:=mbu.mpr
   ⟨a,ha',mf.mpr ⟨hf',ha⟩⟩
  exact mu.mpr (Or.inr (mem_image.mpr ⟨e,heY,heq.symm⟩))
 have hc:=(clc hsub).trans (card_union_le _ _)
 have h1:(Y.image (fun e=>U∪e)).card≤Y.card:=card_image_le
 have h₂:n≤B+(Z.card+Y.card):=by omega
 have h3:(n:ℝ)≤(B:ℝ)+(Z.card+Y.card:ℝ):=mod_cast h₂
 have h4:W≤W^3:=by simpa using L40a_m228 hw (show 1≤3 by decide)
 exact ⟨(clc hz).trans (by omega),by linarith only[h3,hb,h4,hy]⟩
lemma L40a_m102 (D F:Fam n) (B:ℕ) (hB:4≤B)
  (hu:∀U∈D,U.card=B∧pairs U⊆F)
  (W:ℝ) (hw:1≤W) (hb:(B:ℝ)≤W)
  (hd:∀a,((F.filter (fun e=> a∈e)).card:ℝ)≤W^2):
  let J:=(univ:Block n).powersetCard (B+1)
  let Z:=J.filter (fun V=>∃U∈D,U⊆V∧pairs V∩F=pairs U)
  (Z.card:ℝ)≤D.card*(n:ℝ)∧D.card*(n:ℝ)-Z.card≤D.card*(2*W^3):=by
 intro J Z
 let C:=fun U:Block n=>J.filter (fun V=>U⊆V∧pairs V∩F=pairs U)
 have hz:Z=D.biUnion C:=by
  ext V
  simp only[Z,C,mf,mbu]
  constructor
  ·rintro ⟨hV,U,hU,h1,h₂⟩
   exact ⟨U,hU,hV,h1,h₂⟩
  rintro ⟨U,hU,hV,h1,h₂⟩
  exact ⟨hV,U,hU,h1,h₂⟩
 have hd':(↑D:Set (Block n)).PairwiseDisjoint C:=by
  intro U hU V hV hne
  apply Finset.disjoint_left.mpr
  intro X h1 h₂
  have he:pairs U=pairs V:=
   (mf.mp h1).2.2.symm.trans (mf.mp h₂).2.2
  have ha:=(hu U hU).1
  have hb:=(hu V hV).1
  apply hne
  ext a
  exact ⟨fun h=>L40a_m100 U V (by rw[he]) (by omega) h,
   fun h=>L40a_m100 V U (by rw[he]) (by omega) h⟩
 have ht:(Z.card:ℝ)=∑U∈D,((C U).card:ℝ):=by
  rw[hz,card_biUnion hd']
  push_cast
  rfl
 have hm (U:Block n) (h:U∈D):
   ((C U).card:ℝ)≤ n∧(n:ℝ)-(C U).card≤2*W^3:=by
  obtain ⟨h1,h₂⟩:=L40a_m101 U F B (hu U h).1 (hu U h).2 W hw hb hd
  exact ⟨Nat.cast_le.mpr h1,h₂⟩
 have h1:=sls (s:=D) (fun U h=>(hm U h).1)
 have h₂:=sls (s:=D) (fun U h=>(hm U h).2)
 rw[sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h₂
 rw[sum_const,nsmul_eq_mul] at h1
 rw[ht]
 exact ⟨h1,h₂⟩
lemma L40a_m103 (B:ℕ) (h:ℝ) (hh:|h|≤1/4)
  (hh':B*|h|≤1/2) (hb:1≤B):
  let p:=exp h/(exp h+1)
  |(2*p)^B - 1|≤2*B*|h|:=by
 intro p
 have h0:(1:ℝ)≤B:=mod_cast hb
 have h1:=(L40a_m39 h hh B hh').2.2
 have hx:((B:ℝ)^2+2*B)*h^2≤(3/2)*(B:ℝ)*|h|:=by
  have ht:((B:ℝ)^2+2*B)≤3*(B:ℝ)^2:=by nlinarith only[h0]
  have hh0:=L40a_m225 hh' (by positivity:0≤B*|h|)
  have hh2:(B:ℝ)*|h| *(B*|h|)=(B:ℝ)^2*h^2:=by
   rw[←sq,mul_pow,sq_abs]
  rw[hh2] at hh0
  linarith only[L40a_m225 ht (sq_nonneg h),hh0]
 have ht1:=L40a_m226 (le_abs_self h) (Nat.cast_nonneg (α:=ℝ) B)
 have ht2:=L40a_m226 (neg_le_abs h) (Nat.cast_nonneg (α:=ℝ) B)
 change |(2*p)^B-1-B*h/2|≤_ at h1
 rw[abs_le] at h1 ⊢
 constructor<;> linarith only[h1,ht1,ht2,hx]
lemma L40a_m104 (n L D Z W x:ℝ)
  (hn:0< n) (hl:0<L) (_hD:0≤D) (hD':D≤2*n)
  (hw:1≤W) (hZ:0≤Z) (hZ':Z≤D*n) (hz:D*n-Z≤D*(2*W^3))
  (hp:2/L≤W/n^2) (hx:|x-1|≤2*W^2/n):
  |Z*(x/L)-D*n/L|≤4*W^4/n:=by
 have hw0:=zero_lt_one.trans_le hw
 have ha:|Z*(x-1)|≤4*n*W^2:=by
  rw[abs_mul,abs_of_nonneg hZ]
  calc
   _≤Z*(2*W^2/n):=L40a_m226 hx hZ
   _≤(2*n*n)*(2*W^2/n):=L40a_m225
    (hZ'.trans (L40a_m225 hD' hn.le)) (by positivity)
   _=_:=by field_simp; norm_num
 have hb:=L40a_m225 hD' (by positivity:0≤2*W^3)
 have hc:4*n*W^2≤4*n*W^3:=
  L40a_m226 (L40a_m228 hw (by decide)) (by positivity)
 have ht:|Z*x-D*n|≤8*n*W^3:=by
  rw[abs_le] at ha ⊢
  constructor<;> linarith only[ha,hc,hz,hb,hZ']
 rw[←mul_div_assoc,show Z*x/L-D*n/L=(Z*x-D*n)/L by ring,abs_div,abs_of_pos hl]
 calc
  _≤8*n*W^3/L:=L40a_m227 ht hl.le
  _=4*n*W^3*(2/L):=by ring
  _≤4*n*W^3*(W/n^2):=L40a_m226 hp (by positivity)
  _=_:=by field_simp
lemma L40a_m106 (U:Block n) (F:Fam n) (A B:ℕ)
  (hAB:A=B+1) (hb:4≤B) (hu:U.card=A∨U.card=B)
  (hk:(pairs U∩F).card≤1∨
   (U.card=A∧∃W:Block n,W.card=B∧pairs U∩F=pairs W)):
  ¬pairs U⊆F∧((pairs U\F)∪(if U.card=B then {U} else ∅)).Nonempty:=by
 have hc:B≤(pairs U\F).card:=by
  apply L40a_m57 F U B hb (by omega)
  rcases hk with h | ⟨h,h'⟩
  ·exact Or.inl h
  exact Or.inr ⟨h.trans hAB,h'⟩
 have h1:(pairs U\F).Nonempty:=card_pos.mp (by omega)
 obtain ⟨e,he⟩:=h1
 exact ⟨fun h=>(msd.mp he).2 (h (msd.mp he).1),
  e,mu.mpr (Or.inl he)⟩
lemma L40a_m107 (P H D:Fam n) (A B:ℕ)
  (hAB:A=B+1) (hb:4≤B) (R:Block n)
  (hd:∀W∈D,W.card=B):
  let F:=inside (H∪P)
  let X:=(univ:Block n).powersetCard A
  let Y:=R.powersetCard B
  let T:=(X\H)∪(Y\P)
  let E0:=L40a_m219 B F
  let K:=L40a_m221 A T F D E0
  let X0:=X.filter (fun U=>(pairs U∩F).card≤1)
  let Y0:=Y.filter (fun U=>(pairs U∩F).card≤1)
  let Z:=X.filter (fun U=>∃W∈D,W⊆U∧pairs U∩F=pairs W)
  (∀U∈Z,U.card=A∧∃W∈D,pairs U∩F=pairs W)∧
  K=X0∪Y0∪Z∧Disjoint X0 Y0∧Disjoint (X0∪Y0) Z:=by
 intro F X Y T E0 K X0 Y0 Z
 have hp (U) (hu:U∈P):pairs U⊆F:=
  fun _ h=> mbu.mpr ⟨U,mu.mpr (Or.inr hu),h⟩
 have hh (U) (hu:U∈H):pairs U⊆F:=
  fun _ h=> mbu.mpr ⟨U,mu.mpr (Or.inl hu),h⟩
 constructor
 ·intro U hu
  obtain ⟨hx,W,hw,_,h⟩:=mf.mp hu
  exact ⟨(mc.mp hx).2,W,hw,h⟩
 have hx (U) (h:U∈X):U.card=A:=(mc.mp h).2
 have hy (U) (h:U∈Y):U.card=B:=(mc.mp h).2
 have hx' (U) (h:U∈X0):U.card=A:=hx U (mf.mp h).1
 have hy' (U) (h:U∈Y0):U.card=B:=hy U (mf.mp h).1
 constructor
 ·ext U
  constructor
  ·intro h
   obtain ⟨hT,_,hK⟩:=mf.mp h
   apply mu.mpr
   rcases hK with hK | ⟨ha,he⟩
   ·left
    apply mu.mpr
    rcases mu.mp hT with h | h
    ·exact Or.inl (mf.mpr ⟨(msd.mp h).1,hK⟩)
    exact Or.inr (mf.mpr ⟨(msd.mp h).1,hK⟩)
   exact Or.inr (mf.mpr
    ⟨mc.mpr ⟨subset_univ _,ha⟩,he⟩)
  intro h
  rcases mu.mp h with h | h
  ·rcases mu.mp h with h | h
   ·obtain ⟨hu,hk⟩:=mf.mp h
    obtain ⟨hn,he⟩:=L40a_m106 U F A B hAB hb (Or.inl (hx U hu)) (Or.inl hk)
    exact mf.mpr ⟨mu.mpr (Or.inl
     (msd.mpr ⟨hu,fun h'=> hn (hh U h')⟩)),he,Or.inl hk⟩
   obtain ⟨hu,hk⟩:=mf.mp h
   obtain ⟨hn,he⟩:=L40a_m106 U F A B hAB hb (Or.inr (hy U hu)) (Or.inl hk)
   exact mf.mpr ⟨mu.mpr (Or.inr
    (msd.mpr ⟨hu,fun h'=> hn (hp U h')⟩)),he,Or.inl hk⟩
  obtain ⟨hu,W,hw,hs,he⟩:=mf.mp h
  obtain ⟨hn,hne⟩:=L40a_m106 U F A B hAB hb (Or.inl (hx U hu))
   (Or.inr ⟨hx U hu,W,hd W hw,he⟩)
  exact mf.mpr ⟨mu.mpr (Or.inl
   (msd.mpr ⟨hu,fun h'=> hn (hh U h')⟩)),hne,Or.inr ⟨hx U hu,W,hw,hs,he⟩⟩
 constructor
 ·apply Finset.disjoint_left.mpr
  intro U h1 h₂
  have ha:=hx' U h1
  have hb:=hy' U h₂
  omega
 apply Finset.disjoint_left.mpr
 intro U h1 h₂
 obtain ⟨hx0,W,hw,_,he⟩:=mf.mp h₂
 have ha:=hx U hx0
 rcases mu.mp h1 with h | h
 ·have hh':=(mf.mp h).2
  rw[he,pairs,cpc,hd W hw] at hh'
  have hy:=Nat.choose_le_choose 2 hb
  norm_num [show Nat.choose 4 2=6 by decide] at hy
  omega
 have hb:=hy' U h
 omega
lemma L40a_m109 (X:Fam n) (s B:ℕ) (hx:∀U∈X,U.card=s)
  (F:Fam n) (hb:4≤B) (p β:ℝ):
  let E:=fun U=>(pairs U\F)∪(if U.card=B then {U} else ∅)
  let v:=fun e:Block n=> if e.card=B then β else p
  (∑U∈X with (pairs U∩F).card≤1,allOn v (E U))=
   (if s=B then β else 1)*
   (∑U∈X,if (pairs U∩F).card≤1 then p^(pairs U\F).card else 0):=by
 intro E v
 rw[sum_filter,mul_sum]
 apply sum_congr rfl
 intro U hu
 have ht:allOn v (E U)=(if U.card=B then β else 1)*p^(pairs U\F).card:=
  L40a_m108 U F B hb p β
 rw[ht,hx U hu]
 split_ifs<;> ring
lemma L40a_m110 (A B:ℕ) (hAB:A=B+1) (hb:4≤B)
  (D Z F:Fam n) (hz:∀U∈Z,U.card=A∧∃W∈D,pairs U∩F=pairs W)
  (hd:∀W∈D,W.card=B) (p β:ℝ):
  let E:=fun U=>(pairs U\F)∪(if U.card=B then {U} else ∅)
  let v:=fun e:Block n=> if e.card=B then β else p
  (∑U∈Z,allOn v (E U))=(Z.card:ℝ)*p^B:=by
 intro E v
 have he (U) (hu:U∈Z):allOn v (E U)=p^B:=by
  obtain ⟨ha,W,hw,h⟩:=hz U hu
  have hc:=card_sdiff_add_card_inter (pairs U) F
  rw[h,show (pairs W).card=B.choose 2 by
   rw[pairs,cpc,hd W hw],
   show (pairs U).card=B+B.choose 2 by
    rw[pairs,cpc,ha,hAB]
    simpa using Nat.choose_succ_succ B 1] at hc
  have ht:allOn v (E U)=(if U.card=B then β else 1)*p^(pairs U\F).card:=
   L40a_m108 U F B hb p β
  rw[ht,if_neg (by omega:U.card≠B),one_mul,show (pairs U\F).card=B by omega]
 rw[sum_congr rfl he,sum_const,nsmul_eq_mul]
lemma L40a_m111 (H P Q:Fam n) (B:ℕ) (hB:4≤B)
  (hp:P.card≤ n) (hq:Q.card≤ n):
  let lpart:=L40a_m220 B P Q
  let rpart:=L40a_m233 B P Q
  let D:=lpart∪rpart
  D.card≤ n+n∧
  (D.card:ℝ)=num P (fun U=>U.card=B∧∀W∈Q,4*(U∩W).card≤3*B)+
   num Q (fun W=>W.card=B∧∀U∈P,4*(U∩W).card≤3*B)∧
  ∀U∈D,U.card=B∧pairs U⊆inside (H∪(P∪Q)):=by
 intro lpart rpart D
 have hd:Disjoint lpart rpart:=by
  apply Finset.disjoint_left.mpr
  intro U hu hv
  have hx:=(mf.mp hu).2.2 U (mf.mp hv).1
  rw[show U∩U=U by ext; simp,(mf.mp hu).2.1] at hx
  omega
 have hc:D.card=lpart.card+rpart.card:=card_union_of_disjoint hd
 refine ⟨?_,?_,?_⟩
 ·have h1:lpart.card≤ n:=(card_filter_le _ _).trans hp
  have h₂:rpart.card≤ n:=(card_filter_le _ _).trans hq
  exact hc.le.trans (Nat.add_le_add h1 h₂)
 ·have hnum (s:Fam n) (p:Block n→Prop) [dp:DecidablePred p]:
    ((s.filter p).card:ℝ)=num s p:=by
   have he:dp=(fun i=> propDecidable (p i)):=Subsingleton.elim _ _
   subst dp
   rfl
  rw[hc,Nat.cast_add]
  exact congrArg₂ (·+·)
   (hnum P (fun U=>U.card=B∧∀W∈Q,4*(U∩W).card≤3*B))
   (hnum Q (fun W=>W.card=B∧∀U∈P,4*(U∩W).card≤3*B))
 intro U hu
 rcases mu.mp hu with h | h
 ·obtain ⟨h,hb,_⟩:=mf.mp h
  exact ⟨hb,fun _ he=> mbu.mpr ⟨U,mu.mpr (Or.inr (mu.mpr (Or.inl h))),he⟩⟩
 obtain ⟨h,hb,_⟩:=mf.mp h
 exact ⟨hb,fun _ he=> mbu.mpr ⟨U,mu.mpr (Or.inr (mu.mpr (Or.inr h))),he⟩⟩
lemma L40a_m115 (R:Block n) (s:ℕ) (F:Fam n) (hf:F⊆pairs R)
  (hs:2≤ s) (hm:2≤R.card):
  let X:=R.powersetCard s
  let Y:=X.filter (fun U=>Disjoint (pairs U) F)
  (X.card:ℝ)-Y.card≤(X.card:ℝ)*(d s*F.card/d R.card):=by
 intro X Y
 have hp:0< d R.card:=Nat.cast_pos.mpr (Nat.choose_pos hm)
 have hY:((X.card:ℝ)-Y.card)=
   ∑U∈X,if Disjoint (pairs U) F then (0:ℝ) else 1:=by
  have he (U:Block n):(if Disjoint (pairs U) F then (0:ℝ) else 1)=
    1 - (if Disjoint (pairs U) F then (1:ℝ) else 0):=by split<;> norm_num
  simp only[he,sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,
   mul_one,Y]
 rw[hY,←mul_div_assoc,le_div_iff₀ hp]
 have hh:(∑U∈X,if Disjoint (pairs U) F then (0:ℝ) else 1)≤
   ∑U∈X,((pairs U∩F).card:ℝ):=by
  apply sls
  intro U _
  split
  ·positivity
  rename_i h
  obtain ⟨e,h1,h₂⟩:=not_disjoint_iff.mp h
  have he:(pairs U∩F).Nonempty:=⟨e,mi.mpr ⟨h1,h₂⟩⟩
  exact_mod_cast (show 1≤(pairs U∩F).card from card_pos.mpr he)
 refine (L40a_m225 hh hp.le).trans ?_
 unfold X
 rw[L40a_m77 R s F hf hs,cpc,mul_assoc]
lemma L40a_m116 (R M:Block n) (s:ℕ) (hs:1≤ s)
  (hn:100≤(n:ℝ)) (hm:(n:ℝ)≤2*R.card)
  (W:ℝ) (hW:16≤W) (ht:(s:ℝ)≤W):
  let X:=R.powersetCard s
  let Y:=X.filter (fun U=>U⊆M)
  (X.card:ℝ)-Y.card≤((R\M).card:ℝ)*((X.card:ℝ)*W^2/n):=by
 intro X Y
 have hY:((X.card:ℝ)-Y.card)=
   ∑U∈X,if U⊆M then (0:ℝ) else 1:=by
  have he (U:Block n):(if U⊆M then (0:ℝ) else 1)=
    1 - (if U⊆M then (1:ℝ) else 0):=by split<;> norm_num
  simp only[he,sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,
   mul_one,Y]
 have h1 (a:Fin n) (_:a∈R\M):
   (∑U∈X,if ({a}:Block n)⊆U then (1:ℝ) else 0)≤X.card*W^2/n:=by
  unfold X
  rw[cpc]
  simpa using L40a_m79 R {a} s 1 (by simp) (by decide) hs hn hm W hW ht
 have h₂:=sls h1
 rw[sum_const,nsmul_eq_mul,sum_comm] at h₂
 rw[hY]
 refine le_trans ?_ h₂
 apply sls
 intro U hu
 have h0 (a:Fin n) (_:a∈R\M):(0:ℝ)≤ if ({a}:Block n)⊆U then 1 else 0:=
  by split<;> norm_num
 by_cases h:U⊆M
 ·rw[if_pos h]
  exact sum_nonneg h0
 rw[if_neg h]
 rw[Finset.subset_iff] at h
 push Not at h
 obtain ⟨a,ha,ha'⟩:=h
 have ht':a∈R\M:=
  msd.mpr ⟨(mc.mp hu).1 ha,ha'⟩
 have hx:=single_le_sum h0 ht'
 rwa [if_pos (singleton_subset_iff.mpr ha)] at hx
lemma L40a_m117 (R:Block n) (F:Fam n) (s:ℕ) (hf:F⊆pairs R)
  (hs:2≤ s) (hn:100≤(n:ℝ)) (hm:(n:ℝ)≤2*R.card)
  (W:ℝ) (hW:1000≤W) (ht:d s≤W) (hF:(F.card:ℝ)≤ n*W):
  let X:=R.powersetCard s
  let Y:=X.filter (fun U=>Disjoint (pairs U) F)
  (X.card:ℝ)-Y.card≤X.card*(W^3/n):=by
 intro X Y
 have hp:=L40a_m211 hn
 have hw:=L40a_m212 hW
 have hR:2≤R.card:=by exact_mod_cast (show (2:ℝ)≤R.card by linarith only[hn,hm])
 have hM:R.card≤ n:=by simpa using clc (subset_univ R)
 have hN:=(L40a_m91 R.card hn hm hM).1
 refine (L40a_m115 R s F hf hs hR).trans ?_
 apply L40a_m226 _ (by positivity)
 calc
  _≤W*(n*W)/((n:ℝ)^2/16):=by
   refine (div_le_div_of_nonneg_left (by unfold d; positivity) (by positivity) hN).trans ?_
   exact L40a_m227 (mul_le_mul ht hF (by positivity) hw.le) (by positivity)
  _=16*W^2/n:=by field_simp
  _≤_:=L40a_m227
   (by linarith only[L40a_m225 hW (sq_nonneg W),sq_nonneg W]) hp.le
lemma L40a_m118 (R:Block n) (F:Fam n) (A:ℕ)
  (hf:F⊆pairs univ) (ha:2≤A) (hn:100≤(n:ℝ))
  (W u:ℝ) (hW:1000≤W) (hu:1≤ u*n)
  (hm:(n:ℝ)-R.card≤2*(u*n)*W)
  (ha1:(A:ℝ)≤W) (ha2:d A≤W) (hF:(F.card:ℝ)≤ n*W):
  let _X:=(univ:Block n).powersetCard A
  let Y:=L40a_m223 A R F
  (Y.card:ℝ)≤ n.choose A∧(n.choose A:ℝ)-Y.card≤(n.choose A:ℝ)*(W^4*u):=by
 intro X Y
 let L1:=X.filter (fun U=>U⊆R)
 let L2:=X.filter (fun U=>Disjoint (pairs U) F)
 have he:Y=L1∩L2:=by
  ext U
  simp[Y,L1,L2,X,mc]
  tauto
 have hx:X.card=n.choose A:=by
  simp[X,cpc]
 have hn1:(n:ℝ)≤2*((univ:Block n).card:ℝ):=by
  rw[card_univ,Fintype.card_fin]
  linarith only[hn]
 have hc:(((univ:Block n)\R).card:ℝ)=(n:ℝ)-R.card:=by
  rw[card_sdiff_of_subset (subset_univ _),
   Nat.cast_sub (clc (subset_univ _)),card_univ,Fintype.card_fin]
 have h1:(X.card:ℝ) - L1.card≤((n:ℝ)-R.card)*(X.card*W^2/n):=by
  have h:=L40a_m116 univ R A (by omega) hn hn1 W (L40a_m235 hW) ha1
  dsimp only at h
  rw[hc] at h
  exact h
 have h₂:(X.card:ℝ)-L2.card≤X.card*(W^3/n):=
  L40a_m117 univ F A hf ha hn hn1 W hW ha2 hF
 have h3:L1.card+L2.card≤X.card+Y.card:=by
  have h':L1∪L2⊆X:=union_subset (fsb _ _)
   (fsb _ _)
  have h0:=card_union_add_card_inter L1 L2
  rw[he]
  have h'':=clc h'
  omega
 have hp:=L40a_m211 hn
 have hw:=L40a_m212 hW
 have hu1:1/(n:ℝ)≤ u:=(div_le_iff₀ hp).mpr hu
 have hu0:0≤ u:=(by positivity:(0:ℝ)≤1/(n:ℝ)).trans hu1
 rw[←hx]
 have hy:Y⊆X:=by
  rw[he]
  exact inter_subset_left.trans (show L1⊆X from fsb _ _)
 refine ⟨Nat.cast_le.mpr (clc hy),?_⟩
 have h4:(L1.card:ℝ)+L2.card≤(X.card:ℝ)+Y.card:=mod_cast h3
 have h5:(X.card:ℝ)-L1.card≤X.card*(2*W^3*u):=by
  refine h1.trans ((L40a_m225 hm (by positivity)).trans ?_)
  exact le_of_eq (by field_simp)
 have h6:(X.card:ℝ)-L2.card≤X.card*(W^3*u):=by
  refine h₂.trans (L40a_m226 ?_ (by positivity))
  rw[div_eq_mul_inv,←one_div]
  exact L40a_m226 hu1 (by positivity)
 have h7:3*W^3*u≤W^4*u:=by
  apply L40a_m225 _ hu0
  linarith only[L40a_m225 hW (by positivity:0≤W^3),
   show 0≤W^3 by positivity]
 linarith only[h4,h5,h6,L40a_m226 h7 (Nat.cast_nonneg (α:=ℝ) X.card)]
lemma L40a_m119 {α:Type} [DecidableEq α] (X Y:Finset α) (hY:Y⊆X)
  (r:α→α→ℕ) (hr:∀U V,r U V=r V U)
  (a b:ℝ) (ha:0≤ a) (hb:0≤ b)
  (h1:∀U∈X,(∑V∈X,(r U V:ℝ))=a)
  (h₂:∀U∈X,(∑V∈X,(r U V:ℝ)*((r U V:ℝ)-1))≤ b):
  let C:=∑U∈Y,∑V∈Y,if r U V=1 then (1:ℝ) else 0
  C≤X.card*a∧X.card*a-C≤2*((X.card:ℝ)-Y.card)*a+X.card*b:=by
 intro C
 let I:=fun U V=> if r U V=1 then (1:ℝ) else 0
 have hf (U V:α):I U V≤ r U V∧
   (r U V:ℝ)-I U V≤(r U V:ℝ)*((r U V:ℝ)-1):=by
  unfold I
  by_cases h:r U V=1
  ·simp[h]
  by_cases h':r U V=0
  ·simp[h']
  have hh:(2:ℝ)≤ r U V:=by exact_mod_cast (show 2≤ r U V by omega)
  rw[if_neg h]
  constructor<;> nlinarith only[hh]
 have hs (U:α) (hu:U∈X):(∑V∈Y,I U V)≤ a:=by
  rw[←h1 _ hu]
  exact (sls (fun V _=>(hf U V).1)).trans
   (sum_le_sum_of_subset_of_nonneg hY (fun V _ _=> by positivity))
 have hs' (U:α) (hu:U∈X):a-b≤∑V∈X,I U V:=by
  have hx:=(sls (s:=X) (fun V _=>(hf U V).2)).trans (h₂ _ hu)
  rw[sum_sub_distrib,h1 _ hu] at hx
  linarith only[hx]
 have hc:(Y.card:ℝ)≤X.card:=Nat.cast_le.mpr (clc hY)
 have hy:=sls (s:=Y) (fun U hu=> hs U (hY hu))
 rw[sum_const,nsmul_eq_mul] at hy
 refine ⟨hy.trans (L40a_m225 hc ha),?_⟩
 have hl:=sls (s:=Y) (fun U hu=> hs' U (hY hu))
 have hu:=sls (s:=X\Y) (fun V hv=> hs V (msd.mp hv).1)
 rw[sum_const,nsmul_eq_mul,card_sdiff_of_subset hY,
  Nat.cast_sub (clc hY)] at hu
 have he:(∑U∈Y,∑V∈X,I U V)=(∑V∈X\Y,∑U∈Y,I V U)+C:=by
  rw[sum_comm]
  have ht (U V:α):I U V=I V U:=by unfold I; rw[hr U V]
  have hx (V:α):(∑U∈Y,I U V)=∑U∈Y,I V U:=
   sum_congr rfl fun U _=> ht U V
  rw[sum_congr rfl (fun V (_:V∈X)=> hx V)]
  exact (sum_sdiff hY).symm
 rw[sum_const,nsmul_eq_mul,he] at hl
 linarith only[hl,hu,L40a_m225 hc hb]
lemma L40a_m147 (R:Block n) (F:Fam n) (B:ℕ)
  (hB:4≤B) (hn:100≤(n:ℝ)) (hm:(n:ℝ)≤2*R.card)
  (W:ℝ) (hW:1000≤W) (ht:d B≤W) (_hB':(B:ℝ)≤W)
  (hF:(F.card:ℝ)≤ n*W):
  let X:=R.powersetCard B
  let Y:=X.filter (fun U=>Disjoint (pairs U) F)
  ((R.card.choose B:ℝ)-Y.card)≤(R.card.choose B:ℝ)*(W^3/n):=by
 intro X Y
 let M:=(R.card.choose B:ℝ)
 have hx:(X.card:ℝ)=M:=by unfold X M; rw[cpc]
 have he:Y=X.filter (fun U=>Disjoint (pairs U) (F∩pairs R)):=by
  ext U
  simp only[Y,mf]
  by_cases h:U∈X
  ·have hU:=(mc.mp h).1
   have hs (e:Block n) (he:e∈pairs U):e∈pairs R:=by
    obtain ⟨ha,hb⟩:=mc.mp he
    exact mc.mpr ⟨ha.trans hU,hb⟩
   simp only[h,true_and,Finset.disjoint_left,mi]
   exact ⟨fun hd _ h1 h₂=> hd h1 h₂.1,fun hd _ h1 h₂=> hd h1 ⟨h₂,hs _ h1⟩⟩
  simp[h]
 have h0:(X.card:ℝ)-Y.card≤M*(W^3/n):=by
  rw[he,←hx]
  exact L40a_m117 R (F∩pairs R) B inter_subset_right (L40a_m249 hB)
   hn hm W hW ht ((Nat.cast_le.mpr (clc inter_subset_left)).trans hF)
 rwa [hx] at h0
lemma L40a_m120 (R:Block n) (F:Fam n) (B:ℕ)
  (hB:4≤B) (hn:100≤(n:ℝ)) (hm:(n:ℝ)≤2*R.card)
  (W:ℝ) (hW:1000≤W) (ht:d B≤W) (hB':(B:ℝ)≤W)
  (hF:(F.card:ℝ)≤ n*W):
  let X:=R.powersetCard B
  let Y:=X.filter (fun U=>Disjoint (pairs U) F)
  let C:=∑U∈Y,∑V∈Y,if (pairs V∩pairs U).card=1 then (1:ℝ) else 0
  let M:=(R.card.choose B:ℝ)
  let I:=M*(M*d B*d B/d R.card)
  C≤I∧I-C≤2*(M*(W^3/n))*(M*d B*d B/d R.card)+M*(M*W^12/(n:ℝ)^3):=by
 intro X Y C M I
 have hm1:2≤R.card:=by exact_mod_cast (show (2:ℝ)≤R.card by linarith only[hn,hm])
 have hp:=L40a_m211 hn
 have hM:0≤M:=by unfold M; positivity
 have hw:=L40a_m212 hW
 have hd:0< d R.card:=Nat.cast_pos.mpr (Nat.choose_pos hm1)
 have hdB:0< d B:=Nat.cast_pos.mpr (Nat.choose_pos (L40a_m249 hB))
 have hx:(X.card:ℝ)=M:=by unfold X M; rw[cpc]
 have hY:Y⊆X:=fsb _ _
 have h0:M-Y.card≤M*(W^3/n):=
  L40a_m147 R F B hB hn hm W hW ht hB' hF
 let r:=fun U V:Block n=>(pairs V∩pairs U).card
 have hr (U V):r U V=r V U:=by unfold r; rw[Finset.inter_comm]
 have hu (U:Block n) (hU:U∈X):
   pairs U⊆pairs R∧((pairs U).card:ℝ)=d B:=by
  obtain ⟨hu,hu'⟩:=mc.mp hU
  constructor
  ·intro e he
   obtain ⟨ha,hb⟩:=mc.mp he
   exact mc.mpr ⟨ha.trans hu,hb⟩
  rw[pairs,cpc,hu']
  rfl
 have h1 (U) (hU:U∈X):(∑V∈X,(r U V:ℝ))=M*d B*d B/d R.card:=by
  have hh:=L40a_m77 R B (pairs U) (hu U hU).1 (L40a_m249 hB)
  rw[(hu U hU).2] at hh
  exact ((div_eq_iff hd.ne').mpr hh.symm).symm
 have h₂ (U) (hU:U∈X):
   (∑V∈X,(r U V:ℝ)*((r U V:ℝ)-1))≤M*W^12/(n:ℝ)^3:=by
  have hf:((pairs U).card:ℝ)≤W:=(hu U hU).2.le.trans ht
  have hf':((pairs U).card:ℝ)≤(n:ℝ)*W:=
   hf.trans (le_mul_of_one_le_left hw.le (L40a_m234 hn))
  have hf'':((pairs U).card:ℝ)*(n:ℝ)≤ n*W:=by
   rw[mul_comm]
   exact L40a_m226 hf hp.le
  have hf0 (a:Fin n):(((pairs U).filter (fun e=> a∈e)).card:ℝ)≤W^2:=by
   refine (Nat.cast_le.mpr (card_filter_le _ _)).trans (hf.trans ?_)
   nlinarith only[hW]
  have hh:=L40a_m82 R (pairs U) B hn hm W (L40a_m235 hW) hB hB'
   (hu U hU).1 hf' hf0 n hp.le hf''
  apply le_of_mul_le_mul_right _ hp
  rw[show M*W^12/(n:ℝ)^3*n=M*W^12/(n:ℝ)^2 by field_simp]
  exact hh
 obtain ⟨h3,h4⟩:=L40a_m119 X Y hY r hr _ _ (by positivity:0≤M*d B*d B/d R.card)
  (by positivity:0≤M*W^12/(n:ℝ)^3) h1 h₂
 rw[hx] at h3 h4
 refine ⟨h3,h4.trans ?_⟩
 gcongr
lemma L40a_m121 {a b x y t:ℝ}
  (ha:0≤ a) (hb:0≤ b) (_ht:0≤ t) (ht':t≤1)
  (hx:|x-a|≤ t*a) (hy:|y-b|≤ t*b):
  |x*y-a*b|≤(3*t)*(a*b):=by
 have h1:|x|≤2*a:=by
  rw[abs_le] at hx ⊢
  constructor<;> linarith only[hx,ha,L40a_m225 ht' ha]
 have h₂:=mul_le_mul h1 hy (abs_nonneg _) (by positivity)
 have h3:=L40a_m225 hx hb
 rw[←abs_mul,abs_le] at h₂
 rw[←abs_of_nonneg hb,←abs_mul,abs_of_nonneg hb,abs_le] at h3
 rw[abs_le]
 constructor<;> linarith only[h₂,h3]
lemma L40a_m122 (n m M N A c d W u:ℝ)
  (hn:0< n) (hw:1000≤W) (hu:1≤ u*n)
  (hm:n-m≤2*(u*n)*W) (hM:n^2/16≤M) (hN:N≤ n^2)
  (hmn:M≤N) (hMN:N-M≤ n*(n-m)) (ha:0≤A) (hd:1≤ d)
  (hc:c≤A*(A*d*d/M))
  (hc':A*(A*d*d/M)-c≤2*(A*(W^3/n))*(A*d*d/M)+A*(A*W^12/n^3)):
  |c - A*(A*d*d/N)|≤(W^14*u)*(A*(A*d*d/N)):=by
 have hw0:=L40a_m212 hw
 have hw1:=L40a_m213 hw
 have hu0:1/n≤ u:=(div_le_iff₀ hn).mpr hu
 have hu':0≤ u:=(show 0≤1/n by positivity).trans hu0
 have hp:0<M:=by linarith only[hM,show 0< n^2 by positivity]
 have hp':0<N:=hp.trans_le hmn
 let I:=A*(A*d*d/N)
 let J:=A*(A*d*d/M)
 have hd0:=zero_lt_one.trans_le hd
 have hi:0≤I:=by unfold I; positivity
 have hj:0≤J:=by unfold J; positivity
 have he:J*M=I*N:=by unfold J I; field_simp
 have h1:I≤J:=by
  apply le_of_mul_le_mul_right _ hp
  rw[he]
  exact L40a_m226 hmn hi
 have h₂:J≤16*I:=by
  apply le_of_mul_le_mul_right _ hp
  linarith only[he,L40a_m226 hM hi,L40a_m226 hN hi]
 have h3:J-I≤32*W*u*I:=by
  have h0:N-M≤2*n^2*u*W:=
   hMN.trans (by linarith only[L40a_m226 hm hn.le])
  apply le_of_mul_le_mul_right _ hp
  linarith only[he,L40a_m226 h0 hi,
   L40a_m226 hM (by positivity:0≤W*u*I)]
 have h4:A*(A*W^12/n^3)≤W^12/n*I:=by
  have h0:A*A≤I*n^2:=by
   have h1:I*N=A*A*d^2:=by unfold I; field_simp
   linarith only[h1,L40a_m226 hN hi,
    L40a_m226 (one_le_pow₀ hd (n:=2)) (show 0≤A*A by positivity)]
  calc
   _=A*A*(W^12/n^3):=by ring
   _≤I*n^2*(W^12/n^3):=L40a_m225 h0 (by positivity)
   _=_:=by field_simp
 have h5:2*(A*(W^3/n))*(A*d*d/M)≤32*W^3/n*I:=by
  calc
   _=2*(W^3/n)*J:=by unfold J; ring
   _≤2*(W^3/n)*(16*I):=L40a_m226 h₂ (by positivity)
   _=_:=by ring
 have h6:32*W^3/n+W^12/n≤W^14*u:=by
  rw[←add_div,div_eq_mul_inv,←one_div]
  apply mul_le_mul _ hu0 (by positivity) (by positivity)
  linarith only[L40a_m228 hw1 (by decide:3≤12),
   L40a_m228 hw1 (by decide:13≤14),show 0≤W^12 by positivity,
   L40a_m225 hw (show 0≤W^12 by positivity)]
 have h7:32*W*u≤W^14*u:=by
  apply L40a_m225 _ hu'
  linarith only[L40a_m228 hw1 (by decide:2≤14),
   L40a_m225 hw hw0.le,hw0]
 change c≤J at hc
 change J-c≤_ at hc'
 change |c-I|≤W^14*u*I
 rw[abs_le]
 constructor<;> linarith only[hc,hc',h1,h3,h4,h5,
  L40a_m225 h6 hi,L40a_m225 h7 hi]
lemma L40a_m123 {m:ℕ} (f:Fin m→Fin m→ℝ)
  (hd:∀i,f i i=0):
  (∑i,∑j,f i j)=
   ∑i,∑j,if i< j then f i j+f j i else 0:=by
 have h (i j):f i j=
   (if i< j then f i j else 0)+(if j< i then f i j else 0):=by
  rcases lt_trichotomy i j with h | rfl | h
  ·simp[h,lt_asymm h]
  ·simp[hd]
  ·simp[h,lt_asymm h]
 have he (i j):(if i< j then f i j+f j i else 0)=
   (if i< j then f i j else 0)+(if i< j then f j i else 0):=by
  split<;> simp
 calc
  _=∑i,∑j,((if i< j then f i j else 0)+(if j< i then f i j else 0)):=
   sum_congr rfl fun i _=> sum_congr rfl fun j _=> h i j
  _=_:=by
   simp only[he,sum_add_distrib]
   congr 1
   rw[sum_comm]
lemma L40a_m124 {ι α:Type} [DecidableEq ι] [DecidableEq α]
  (K:Finset ι) (E:ι→Finset α)
  (S:ι→ι→Prop) (f v:ι→ι→ℝ)
  (hs:∀i j,S i j↔S j i)
  (h0:∀i j,S i j→ i≠j∧¬Disjoint (E i) (E j))
  (h1:∀i j,S i j→ v i j=f i j+f j i)
  (h₂:∀i j,¬S i j→ f i j=0)
  {m:ℕ} (z:Fin m→ι) (hz:Function.Injective z) (him:univ.image z=K):
  let J:=(univ:Finset (Fin m×Fin m)).filter
   fun ij=> ij.1< ij.2∧¬Disjoint (E (z ij.1)) (E (z ij.2))
  let D:=J.filter (fun ij=>S (z ij.1) (z ij.2))
  (∑ij∈D,v (z ij.1) (z ij.2))=∑U∈K,∑V∈K,f U V:=by
 intro J D
 have hd (i):f (z i) (z i)=0:=
  h₂ _ _ (fun h=>(h0 _ _ h).1 rfl)
 have ht:(∑U∈K,∑V∈K,f U V)=
   ∑i,∑j,if i< j then f (z i) (z j)+f (z j) (z i) else 0:=by
  rw[←him]
  simp only[sum_image hz.injOn]
  exact L40a_m123 (fun i j=> f (z i) (z j)) hd
 rw[ht]
 unfold D J
 rw[sum_filter,sum_filter,←univ_product_univ,sum_product]
 apply sum_congr rfl
 intro i _
 apply sum_congr rfl
 intro j _
 dsimp only
 by_cases h:S (z i) (z j)
 ·simp[h,(h0 _ _ h).2,h1 _ _ h]
 have h':¬S (z j) (z i):=fun h'=> h ((hs _ _).mpr h')
 simp[h,h₂ _ _ h,h₂ _ _ h']
lemma L40a_m125 (K X Y:Fam n) (A B:ℕ) (hAB:A=B+1)
  (hX:X⊆K) (hY:Y⊆K)
  (hx:∀U∈X,U.card=A∧∀V∈U.powersetCard B,V∈Y)
  (hy:∀V∈Y,V.card=B) (a b:ℝ):
  let f:=fun U V=>(if U∈X∧V∈Y∧V⊆U then a else 0)+
   (if U∈Y∧V∈Y∧(pairs V∩pairs U).card=1 then b/2 else 0)
  let C:=∑U∈Y,∑V∈Y,if (pairs V∩pairs U).card=1 then (1:ℝ) else 0
  (∑U∈K,∑V∈K,f U V)=X.card*((A:ℝ)*a)+C*(b/2):=by
 intro f C
 have h1 (U:Block n):(∑V∈K,if U∈X∧V∈Y∧V⊆U then a else 0)=
   if U∈X then A*a else 0:=by
  by_cases h:U∈X
  ·have h0:K.filter (fun V=>U∈X∧V∈Y∧V⊆U)=U.powersetCard B:=by
    ext V
    constructor
    ·intro hV
     obtain ⟨_,_,hv,hvu⟩:=mf.mp hV
     exact mc.mpr ⟨hvu,hy V hv⟩
    intro hV
    have hv:=(hx U h).2 V hV
    exact mf.mpr ⟨hY hv,h,hv,(mc.mp hV).1⟩
   rw[if_pos h,←sum_filter,h0,sum_const,nsmul_eq_mul,
    cpc,(hx U h).1,hAB,Nat.choose_succ_self_right]
  simp[h]
 have h₂ (U:Block n):
   (∑V∈K,if U∈Y∧V∈Y∧(pairs V∩pairs U).card=1 then b/2 else 0)=
    if U∈Y then (∑V∈Y,if (pairs V∩pairs U).card=1 then (1:ℝ) else 0)*(b/2)
    else 0:=by
  by_cases h:U∈Y
  ·rw[if_pos h,sum_mul]
   symm
   refine (sum_congr rfl (g:=fun V=>
    if U∈Y∧V∈Y∧(pairs V∩pairs U).card=1 then b/2 else 0) ?_).trans ?_
   ·intro V hv
    by_cases h':(pairs V∩pairs U).card=1<;> simp[h,hv,h']
   exact sum_subset hY (fun V _ hv=> by simp[hv])
  simp[h]
 have hf (Z:Fam n) (hz:Z⊆K):K.filter (fun U=>U∈Z)=Z:=by
  ext U
  exact ⟨fun h=>(mf.mp h).2,fun h=> mf.mpr ⟨hz h,h⟩⟩
 unfold f
 simp only[sum_add_distrib,h1,h₂]
 rw[←sum_filter,←sum_filter,hf X hX,hf Y hY,sum_const,nsmul_eq_mul]
 unfold C
 rw[sum_mul]
lemma L40a_m126 (F:Fam n) (B:ℕ) (hb:4≤B) (p β:ℝ)
  (U V:Block n) (hu:Disjoint (pairs U) F) (hv:Disjoint (pairs V) F)
  (hU:U.card=B+1) (hV:V.card=B) (h:V⊆U):
  let E:=fun L=>(pairs L\F)∪(if L.card=B then {L} else ∅)
  let v:=fun e:Block n=> if e.card=B then β else p
  U≠V∧¬Disjoint (E U) (E V)∧
   allOn v (E U∪E V) - allOn v (E U)*allOn v (E V)=
    p^((B+1).choose 2)*β*(1-p^(B.choose 2)):=by
 intro E v
 have h1:E U=pairs U:=by
  unfold E
  simp[hU,sdiff_eq_self_of_disjoint hu]
 have h₂:E V=pairs V∪{V}:=by
  unfold E
  simp[hV,sdiff_eq_self_of_disjoint hv]
 have hs:pairs V⊆pairs U:=by
  intro e he
  obtain ⟨ha,hb⟩:=mc.mp he
  exact mc.mpr ⟨ha.trans h,hb⟩
 have hn:V∉pairs U:=by
  intro he
  have:=(mc.mp he).2
  omega
 have hx:E U∪E V=insert V (E U):=by
  rw[h1,h₂,←Finset.union_assoc,union_eq_left.mpr hs]
  ext e
  simp
 have h3:V∉E U:=by rw[h1]; exact hn
 have hne:U≠V:=by intro h; subst V; omega
 refine ⟨hne,?_,?_⟩
 ·rw[h1,h₂]
  have h0:0<(pairs V).card:=by
   rw[pairs,cpc,hV]
   exact Nat.choose_pos (by omega)
  obtain ⟨e,he⟩:=card_pos.mp h0
  exact not_disjoint_iff.mpr ⟨e,hs he,mu.mpr (Or.inl he)⟩
 have ha:allOn v (E U)=p^((B+1).choose 2):=by
  have hh:=L40a_m108 U F B hb p β
  simp only[sdiff_eq_self_of_disjoint hu,hU,if_neg (Nat.succ_ne_self B),
   Finset.union_empty,one_mul] at hh
  rw[show (pairs U).card=(B+1).choose 2 by rw[pairs,cpc,hU]] at hh
  rw[h1]
  exact hh
 have hb':allOn v (E V)=β*p^(B.choose 2):=by
  have hh:=L40a_m108 V F B hb p β
  simp only[sdiff_eq_self_of_disjoint hv,hV] at hh
  rw[show (pairs V).card=B.choose 2 by rw[pairs,cpc,hV]] at hh
  rw[h₂]
  exact hh
 have hc:allOn v (E U∪E V)=β*allOn v (E U):=by
  rw[hx,allOn,prod_insert h3]
  simp[v,hV,allOn]
 rw[hc,ha,hb']
 ring
lemma L40a_m127 (F:Fam n) (B:ℕ) (hb:4≤B) (h β:ℝ)
  (U V:Block n) (hu:Disjoint (pairs U) F) (hv:Disjoint (pairs V) F)
  (hU:U.card=B) (hV:V.card=B) (hh:(pairs V∩pairs U).card=1):
  let p:=exp h/(exp h+1)
  let E:=fun L=>(pairs L\F)∪(if L.card=B then {L} else ∅)
  let v:=fun e:Block n=> if e.card=B then β else p
  U≠V∧¬Disjoint (E U) (E V)∧
   allOn v (E U∪E V) - allOn v (E U)*allOn v (E V)=
    (β*p^(B.choose 2))^2*exp (-h):=by
 intro p E v
 have hne:U≠V:=by
  intro he
  rw[he,show pairs V∩pairs V=pairs V by ext; simp,
   pairs,cpc,hV] at hh
  have hy:=Nat.choose_le_choose 2 hb
  rw[show Nat.choose 4 2=6 by decide] at hy
  omega
 have h1 (L:Block n) (hL:L.card=B) (h:Disjoint (pairs L) F):
   E L=pairs L∪{L}:=by
  unfold E
  simp[hL,sdiff_eq_self_of_disjoint h]
 have h₂:E U∩E V=pairs V∩pairs U:=by
  rw[h1 U hU hu,h1 V hV hv]
  ext e
  have ha:e∈pairs U→ e≠V:=fun he hh=>
   (by have:=(mc.mp he).2; rw[hh,hV] at this; omega)
  have hb:e∈pairs V→ e≠U:=fun he hh=>
   (by have:=(mc.mp he).2; rw[hh,hU] at this; omega)
  simp only[mu,mi,Finset.mem_singleton]
  grind
 obtain ⟨e,he⟩:=card_eq_one.mp hh
 have hc:e.card=2:=by
  have hm:e∈pairs V∩pairs U:=by rw[he]; simp
  exact (mc.mp (mi.mp hm).1).2
 refine ⟨hne,?_,?_⟩
 ·rw[disjoint_iff_inter_eq_empty,h₂,he]
  simp
 have ht (L:Block n) (hL:L.card=B) (h:Disjoint (pairs L) F):
   allOn v (E L)=β*p^(B.choose 2):=by
  have hx:=L40a_m108 L F B hb p β
  simp only[sdiff_eq_self_of_disjoint h,hL] at hx
  rw[show (pairs L).card=B.choose 2 by rw[pairs,cpc,hL]] at hx
  rw[h1 L hL h]
  exact hx
 have hp:0< p:=by unfold p; positivity
 have he':allOn v (E U∩E V)=p:=by
  rw[h₂,he,allOn,prod_singleton]
  exact if_neg (by omega)
 have hx:allOn v (E U∪E V)*allOn v (E U∩E V)=
   allOn v (E U)*allOn v (E V):=prod_union_inter
 rw[he',ht U hU hu,ht V hV hv,←sq] at hx
 rw[ht U hU hu,ht V hV hv,←sq,←(div_eq_iff hp.ne').mpr hx.symm]
 have ht':1/p - 1=exp (-h):=by
  unfold p
  rw[exp_neg]
  field_simp
  ring
 rw[←ht']
 ring
lemma L40a_m128 (K X Y:Fam n) (A B:ℕ) (hAB:A=B+1)
  (hX:X⊆K) (hY:Y⊆K)
  (hx:∀U∈X,U.card=A∧∀V∈U.powersetCard B,V∈Y)
  (hy:∀V∈Y,V.card=B) (a b:ℝ)
  (E:Block n→Fam n) (p:Block n→ℝ)
  {m:ℕ} (z:Fin m→Block n) (hz:Function.Injective z) (him:univ.image z=K):
  let v:=fun U V=> allOn p (E U∪E V) - allOn p (E U)*allOn p (E V)
  let r:=fun U V=>U∈X∧V∈Y∧V⊆U
  let t:=fun U V=>U∈Y∧V∈Y∧(pairs V∩pairs U).card=1
  let S:=fun U V=> r U V∨r V U∨t U V
  let C:=∑U∈Y,∑V∈Y,if (pairs V∩pairs U).card=1 then (1:ℝ) else 0
  let J:=(univ:Finset (Fin m×Fin m)).filter
   fun ij=> ij.1< ij.2∧¬Disjoint (E (z ij.1)) (E (z ij.2))
  let D:=J.filter (fun ij=>S (z ij.1) (z ij.2))
  (∀U V,r U V→U≠V∧¬Disjoint (E U) (E V)∧v U V=a)→
  (∀U V,t U V→U≠V∧¬Disjoint (E U) (E V)∧v U V=b)→
  (∑ij∈D,v (z ij.1) (z ij.2))=X.card*((A:ℝ)*a)+C*(b/2):=by
 intro v r t S C J D hr ht
 let f:=fun U V=>(if r U V then a else 0)+(if t U V then b/2 else 0)
 have te (U V):t U V↔t V U:=by
  unfold t
  rw[Finset.inter_comm]
  tauto
 have he (U V):S U V↔S V U:=by
  unfold S
  rw[te U V]
  tauto
 have hs (U V):S U V→U≠V∧¬Disjoint (E U) (E V):=by
  rintro (h | h | h)
  ·exact ⟨(hr _ _ h).1,(hr _ _ h).2.1⟩
  ·exact ⟨(hr _ _ h).1.symm,fun hd=>(hr _ _ h).2.1 hd.symm⟩
  exact ⟨(ht _ _ h).1,(ht _ _ h).2.1⟩
 have hne (U) (h:U∈X) (h':U∈Y):False:=by
  have h1:=(hx U h).1
  have h₂:=hy U h'
  omega
 have h1 (U V) (h:r U V):v U V=f U V+f V U:=by
  have h0:U∉Y:=hne U h.1
  have h1:¬r V U:=fun h'=> h0 h'.2.1
  have h₂:¬t U V:=fun h'=> h0 h'.1
  have h3:¬t V U:=fun h'=> h0 h'.2.1
  simp[f,h,h1,h₂,h3,(hr _ _ h).2.2]
 have h₂ (U V) (h:S U V):v U V=f U V+f V U:=by
  rcases h with h | h | h
  ·exact h1 U V h
  ·have hv:v U V=v V U:=by unfold v; rw[Finset.union_comm,mul_comm]
   rw[hv,h1 V U h,add_comm]
  have h0:¬r U V:=fun h'=> hne U h'.1 h.1
  have h1:¬r V U:=fun h'=> hne V h'.1 h.2.1
  have h3:=(te U V).mp h
  simp only[f,h0,h1,h,h3,if_false,if_true,(ht _ _ h).2.2]
  ring
 have h3 (U V) (h:¬S U V):f U V=0:=by
  have h1:¬r U V:=fun h'=> h (Or.inl h')
  have h₂:¬t U V:=fun h'=> h (Or.inr (Or.inr h'))
  simp[f,h1,h₂]
 refine Eq.trans ?_ ((L40a_m124 K E S f v he hs h₂ h3 z hz him).trans ?_)
 ·apply sum_congr _ (fun _ _=> rfl)
  ext
  simp only[D,J,mf]
 refine Eq.trans ?_ (L40a_m125 K X Y A B hAB hX hY hx hy a b)
 apply sum_congr rfl
 intro U _
 apply sum_congr rfl
 intro V _
 unfold f r t
 by_cases h:U∈X∧V∈Y∧V⊆U<;>
  by_cases h':U∈Y∧V∈Y∧(pairs V∩pairs U).card=1<;>
  simp only[h,h',if_false]
lemma L40a_m131 (t a b x y e:ℝ)
  (ha:0≤ a) (hb:0≤ b) (ht:0≤ t) (ht':100*t≤1)
  (hx:|x-a|≤ t*a) (hy:|y-b|≤ t*b) (he:|e-1|≤ t*1):
  |x*y*e-a*b|≤9*t*(a*b):=by
 have h:=L40a_m121 ha hb ht (by linarith only[ht,ht']) hx hy
 have h0:=L40a_m121 (mul_nonneg ha hb) L40a_m232
  (by positivity:0≤3*t) (by linarith only[ht,ht']) h (he.trans (by linarith only[ht]))
 rw[mul_one] at h0
 linarith only[h0]
lemma L40a_m132 (t A M I C X a b q x y β e:ℝ)
  (ht:0≤ t) (ht':100*t≤1) (hA:0≤A) (hM:0≤M) (hI:0≤I)
  (ha:0≤ a) (hb:0≤ b) (hq:0≤ q)
  (hX:|X-M|≤ t*M) (hC:|C-I|≤ t*I)
  (hx:|x-a|≤ t*a) (hy:|y-b|≤ t*b) (hβ:|β-q|≤ t*q)
  (he:|e-1|≤ t*1) (hy':|(1-y)-1|≤ t*1):
  let D:=M*A*a*q+I*(q*b)^2/2
  |(X*(A*(x*β*(1-y)))+C*((β*y)^2*e/2)) - D|≤100*t*D:=by
 intro D
 have h1:=L40a_m131 t a q x β (1-y) ha hq ht ht' hx hβ hy'
 have h₂:=L40a_m121 hM (mul_nonneg ha hq) (by positivity:0≤9*t)
  (by linarith only[ht,ht']) (hX.trans (by linarith only[mul_nonneg ht hM])) h1
 have h3:=L40a_m121 hq hb ht (by linarith only[ht,ht']) hβ hy
 have h4:=L40a_m121 (mul_nonneg hq hb) (mul_nonneg hq hb)
  (by positivity:0≤3*t) (by linarith only[ht,ht']) h3 h3
 rw[←sq,←sq] at h4
 have h5:=L40a_m121 (sq_nonneg (q*b)) L40a_m232
  (by positivity:0≤3*(3*t)) (by linarith only[ht,ht']) h4
  (he.trans (by linarith only[ht]))
 rw[mul_one] at h5
 have h6:=L40a_m121 hI (sq_nonneg (q*b))
  (by positivity:0≤3*(3*(3*t))) (by linarith only[ht,ht'])
  (hC.trans (by linarith only[mul_nonneg ht hI])) h5
 rw[abs_le] at h₂ h6
 unfold D
 rw[abs_le]
 constructor<;> linarith only[L40a_m226 h₂.1 hA,
  L40a_m226 h₂.2 hA,h6,
  show 0≤ t*M*A*a*q by positivity,show 0≤ t*I*(q*b)^2 by positivity]
lemma L40a_m138 {α:Type} [DecidableEq α] (p:α→ℝ) (U V:Finset α):
  allOn p (U∪V)=allOn p U*allOn p (V\U):=by
 have h:U∪V=U∪(V\U):=by
  ext
  simp only[mu,msd]
  tauto
 have hd:Disjoint U (V\U):=Finset.disjoint_left.mpr
  fun _ hu hv=>(msd.mp hv).2 hu
 rw[h,allOn,prod_union hd]
 rfl
lemma L40a_m139 {α:Type} [DecidableEq α] (p:α→ℝ)
  (hp:∀e,0≤ p e∧p e≤3/4) (U V:Finset α) (h:¬Disjoint U V):
  allOn p (U∪V)≤4*(allOn p (U∪V) - allOn p U*allOn p V):=by
 obtain ⟨e,hu,hv⟩:=not_disjoint_iff.mp h
 have h1:allOn p (U∩V)≤3/4:=by
  unfold allOn
  rw[←mul_prod_erase _ p (mi.mpr ⟨hu,hv⟩)]
  apply le_trans _ (hp e).2
  exact mul_le_of_le_one_right (hp e).1 (prod_le_one (fun i _=>(hp i).1)
   (fun i _=>(hp i).2.trans (by norm_num)))
 have h₂:0≤ allOn p (U∪V):=prod_nonneg (fun i _=>(hp i).1)
 have h3:allOn p (U∪V)*allOn p (U∩V)=
   allOn p U*allOn p V:=prod_union_inter
 linarith only[h3,L40a_m226 h1 h₂]
lemma L40a_m141 {ι α:Type} [DecidableEq ι] [DecidableEq α]
  (K:Finset ι) (E:ι→Finset α) (p:α→ℝ)
  (hp:∀e,0≤ p e∧p e≤3/4)
  {m:ℕ} (z:Fin m→ι) (hz:Function.Injective z) (him:univ.image z=K)
  (D:Finset (Fin m×Fin m)) (M:ℝ) (hm:0≤M)
  (hd:∀ij∈D,¬Disjoint (E (z ij.1)) (E (z ij.2)))
  (hr:∀ij∈D,let U:=E (z ij.1)∪E (z ij.2)
   (∑V∈K with V≠z ij.1∧V≠z ij.2∧¬Disjoint (E V) U,
    allOn p (E V\U))≤M):
  let X:=fun i=>E (z i)
  let cov:=fun ij:Fin m×Fin m=>
   allOn p (X ij.1∪X ij.2) - allOn p (X ij.1)*allOn p (X ij.2)
  let corr:=∑ij∈D,
   let U:=X ij.1∪X ij.2
   allOn p U*(∑k∈univ with k≠ij.1∧k≠ij.2∧¬Disjoint (X k) U,
    allOn p (X k\U))
  corr≤4*(∑ij∈D,cov ij)*M:=by
 intro X cov corr
 unfold corr
 rw[mul_sum,sum_mul]
 apply sls
 intro ij hij
 let U:=X ij.1∪X ij.2
 have h:=hr ij hij
 dsimp only at h ⊢
 have hne (i j):z i≠z j↔i≠j:=⟨fun h' e=> h' (congrArg z e),fun h' e=> h' (hz e)⟩
 rw[sum_filter,←him,sum_image hz.injOn] at h
 simp only[hne] at h
 rw[sum_filter]
 have ht:=L40a_m139 p hp _ _ (hd ij hij)
 have hu:0≤ allOn p U:=prod_nonneg (fun i _=>(hp i).1)
 exact (L40a_m226 h hu).trans (L40a_m225 ht hm)
lemma L40a_m143 {ι α:Type} [DecidableEq ι] [DecidableEq α]
  (K:Finset ι) (E:ι→Finset α) (p:α→ℝ) (hp:∀e,0≤ p e)
  (S G:ι→ι→Prop) [DecidableRel S] [DecidableRel G]
  (h0:∀i,¬G i i)
  (h1:∀i∈K,∀j∈K,i≠j→¬Disjoint (E i) (E j)→¬S i j→G i j∨G j i)
  {m:ℕ} (z:Fin m→ι) (hz:Function.Injective z) (him:univ.image z=K):
  let J:=(univ:Finset (Fin m×Fin m)).filter
   fun ij=> ij.1< ij.2∧¬Disjoint (E (z ij.1)) (E (z ij.2))
  let D:=J.filter (fun ij=>S (z ij.1) (z ij.2))
  (∑ij∈J\D,allOn p (E (z ij.1)∪E (z ij.2)))≤
   ∑U∈K,allOn p (E U)*∑V∈K with G U V,allOn p (E V\E U):=by
 intro J D
 let f:=fun i j=> if G (z i) (z j) then allOn p (E (z i)∪E (z j)) else 0
 have h3 (i j):0≤ f i j:=by
  unfold f
  split
  ·exact prod_nonneg fun e _=> hp e
  exact le_rfl
 have h4 (i):z i∈K:=by
  rw[←him]
  exact mem_image.mpr ⟨i,mem_univ i,rfl⟩
 have he:(∑U∈K,allOn p (E U)*∑V∈K with G U V,allOn p (E V\E U))=
   ∑i,∑j,f i j:=by
  rw[←him]
  simp only[sum_filter,sum_image hz.injOn,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h:G (z i) (z j)<;> simp[f,h,L40a_m138]
 have hd (i):f i i=0:=if_neg (h0 _)
 rw[he,L40a_m123 f hd,←sum_product' (f:=fun i j=>
  if i< j then f i j+f j i else 0),univ_product_univ]
 have hn (ij:Fin m×Fin m) (_:ij∈univ) (_:ij∉J\D):
   0≤ if ij.1< ij.2 then f ij.1 ij.2+f ij.2 ij.1 else 0:=by
  split
  ·exact add_nonneg (h3 _ _) (h3 _ _)
  exact le_rfl
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ _) hn)
 apply sls
 rintro ⟨i,j⟩ h
 obtain ⟨hh,h'⟩:=msd.mp h
 obtain ⟨_,hlt,hij⟩:=mf.mp hh
 have hS:¬S (z i) (z j):=fun h=> h' (mf.mpr ⟨hh,h⟩)
 dsimp only at hlt hij ⊢
 rw[if_pos hlt]
 rcases h1 _ (h4 i) _ (h4 j) (fun h=>(ne_of_lt hlt) (hz h)) hij hS with h | h
 ·have he:f i j=allOn p (E (z i)∪E (z j)):=if_pos h
  linarith only[he,h3 j i]
 have he:f j i=allOn p (E (z j)∪E (z i)):=if_pos h
 rw[Finset.union_comm] at he
 linarith only[he,h3 i j]
lemma L40a_m145 (X Y:Fam n) (M:ℕ)
  (hX:X.card≤M) (hY:Y⊆X)
  (w g:Block n→ℝ) (c r t δ:ℝ)
  (hc:0≤ c) (hr:0≤ r) (ht:0≤ t)
  (hx:∀U∈X,0≤ w U∧w U≤ c)
  (hy:(M:ℝ)-Y.card≤M*δ)
  (hg:∀U∈X,g U≤ r+(if U∈Y then 0 else t)):
  (∑U∈X,w U*g U)≤M*c*(r+δ*t):=by
 have he:X.filter (fun U=>U∈Y)=Y:=by
  ext U
  exact ⟨fun h=>(mf.mp h).2,fun h=> mf.mpr ⟨hY h,h⟩⟩
 have hr' (U):(if U∈Y then (0:ℝ) else t)=t - (if U∈Y then t else 0):=by
  split<;> ring
 have h1:(∑U∈X,w U*g U)≤∑U∈X,c*(r+(if U∈Y then 0 else t)):=by
  apply sls
  intro U hu
  have hh:0≤ r+(if U∈Y then 0 else t):=by split<;> positivity
  exact (L40a_m226 (hg U hu) (hx U hu).1).trans
   (L40a_m225 (hx U hu).2 hh)
 refine h1.trans ?_
 simp only[←mul_sum,hr',sum_add_distrib,sum_sub_distrib,
  ←sum_filter,he,sum_const,nsmul_eq_mul]
 have h₂:(X.card:ℝ)≤M:=Nat.cast_le.mpr hX
 have h4:(X.card:ℝ)-Y.card≤M*δ:=by linarith only[h₂,hy]
 have h5:=L40a_m225 h4 ht
 have h6:=L40a_m225 h₂ hr
 linarith only[L40a_m226 h5 hc,L40a_m226 h6 hc]
lemma L40a_m152 (n s i:ℕ) (hi:i≤ s)
  (hs:(s:ℝ)≤(n:ℝ)/2) (W:ℝ) (hw:2≤W) (hw':(s:ℝ)≤W):
  (n.choose (s-i):ℝ)*(n:ℝ)^i≤(n.choose s:ℝ)*(W^2)^i:=by
 have hw0:0<W:=lt_of_lt_of_le L40a_m231 hw
 induction i with
 | zero=> simp
 | succ i ih=>
  let j:=s-(i+1)
  have hj:j+1=s-i:=by unfold j; omega
  have hj':(j:ℝ)+1≤ s:=by exact_mod_cast (show j+1≤ s by omega)
  have hjn:j≤ n:=by exact_mod_cast (show (j:ℝ)≤ n by linarith only[hs,hj'])
  have he:(n.choose j:ℝ)*((n:ℝ)-j)=(n.choose (j+1):ℝ)*(j+1:ℝ):=by
   rw[←Nat.cast_sub hjn]
   exact_mod_cast (Nat.choose_succ_right_eq n j).symm
  have h1:(n.choose j:ℝ)*n≤(n.choose (s-i):ℝ)*W^2:=by
   rw[←hj]
   have h0:=L40a_m226
    (show (n:ℝ)≤2*((n:ℝ)-j) by linarith only[hs,hj'])
    (by positivity:0≤(n.choose j:ℝ))
   have h₂:=L40a_m226
    (show 2*((j:ℝ)+1)≤W^2 by nlinarith only[hw,hw',hj'])
    (by positivity:0≤(n.choose (j+1):ℝ))
   linarith only[h0,h₂,he]
  rw[pow_succ,pow_succ]
  change (n.choose j:ℝ)*_≤_
  linarith only[L40a_m225 (ih (by omega)) (sq_nonneg W),
   L40a_m225 h1 (by positivity:0≤(n:ℝ)^i)]
lemma L40a_m153 (J:Fam n) (s i:ℕ) (W:ℝ)
  (hs:(s:ℝ)≤(n:ℝ)/2) (hw:2≤W) (hw':(s:ℝ)≤W)
  (N:Block n→Block n)
  (hd:∀C:Block n,C.card≤ s→((N C).card:ℝ)≤W^2)
  (hj:∀U∈J,U.card=s∧∃C⊆U,(U\C).card=i∧U\C⊆N C):
  (J.card:ℝ)*(n:ℝ)^i≤(n.choose s:ℝ)*(W^4)^i:=by
 by_cases hJ:J.Nonempty
 ·obtain ⟨U,hU⟩:=hJ
  obtain ⟨hc,C,_,he,_⟩:=hj U hU
  have hi:i≤ s:=he.symm.le.trans ((clc sdiff_subset).trans hc.le)
  let X:=(univ:Block n).powersetCard (s-i)
  let f:=fun C=>((N C).powersetCard i).image (fun D=>C∪D)
  have h1:J⊆X.biUnion f:=by
   intro U hU
   obtain ⟨hc,C,hs,he,hn⟩:=hj U hU
   have ht:C.card=s-i:=by
    rw[card_sdiff_of_subset hs,hc] at he
    have:=clc hs
    omega
   refine mbu.mpr ⟨C,mc.mpr
    ⟨subset_univ _,ht⟩,mem_image.mpr
    ⟨U\C,mc.mpr ⟨hn,he⟩,?_⟩⟩
   ext a
   simp only[mu,msd]
   have hx:a∈C→ a∈U:=fun h=> hs h
   tauto
  have h₂:(J.card:ℝ)≤(n.choose (s-i):ℝ)*(W^2)^i:=by
   have h3:(J.card:ℝ)≤∑C∈X,((f C).card:ℝ):=by
    exact_mod_cast (clc h1).trans card_biUnion_le
   have h4 (C) (hC:C∈X):((f C).card:ℝ)≤(W^2)^i:=by
    refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw[cpc]
    have hc:C.card=s-i:=(mc.mp hC).2
    exact (Nat.cast_le.mpr (Nat.choose_le_pow _ _)).trans
     (by rw[Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (hd _ (by omega)) i)
   refine (h3.trans (sls h4)).trans ?_
   simp[X,cpc]
  have ht:=L40a_m225 (L40a_m152 n s i hi hs W hw hw')
   (pow_nonneg (sq_nonneg W) i)
  refine (L40a_m225 h₂ (by positivity:0≤(n:ℝ)^i)).trans ?_
  rw[mul_assoc,mul_comm ((W^2)^i),←mul_assoc]
  refine ht.trans ?_
  rw[mul_assoc,←mul_pow,←pow_add]
 have he:J=∅:=by ext U; simp; exact fun h=> hJ ⟨U,h⟩
 have hw0:0<W:=lt_of_lt_of_le L40a_m231 hw
 rw[he,card_empty,Nat.cast_zero,zero_mul]
 positivity
lemma L40a_m156 (D:Block n) (J:Fam n) (s l:ℕ)
  (hd:D.card≤ s+1)
  (W:ℝ) (hw:1≤W) (hw':(D.card:ℝ)≤W)
  (hj:∀U∈J,U.card=s∧(U\D).card=l):
  (J.card:ℝ)≤W^(l+1)*(n:ℝ)^l:=by
 have hw0:=zero_lt_one.trans_le hw
 by_cases hJ:J.Nonempty
 ·obtain ⟨U,hU⟩:=hJ
  let i:=s-l
  have ht (U) (hu:U∈J):(U∩D).card=i:=by
   have hh:=card_sdiff_add_card_inter U D
   obtain ⟨h1,h₂⟩:=hj U hu
   unfold i
   omega
  have hi:i≤D.card:=
   (ht U hU).symm.le.trans (clc inter_subset_right)
  have h1:(D.card.choose i:ℝ)≤W^(l+1):=by
   rw[←Nat.choose_symm hi]
   have h₂:(D.card.choose (D.card-i):ℝ)≤(D.card:ℝ)^(D.card-i):=by
    exact_mod_cast Nat.choose_le_pow D.card (D.card-i)
   refine (h₂.trans (pow_le_pow_left₀ (by positivity) hw' _)).trans ?_
   exact L40a_m228 hw (by unfold i; omega)
  let X:=D.powersetCard i
  let Y:=(univ:Block n).powersetCard l
  have h3:J⊆(X×ˢY).image (fun uv=> uv.1∪uv.2):=by
   intro U hu
   refine mem_image.mpr ⟨(U∩D,U\D),mem_product.mpr
    ⟨mc.mpr ⟨inter_subset_right,ht U hu⟩,
     mc.mpr ⟨subset_univ _,(hj U hu).2⟩⟩,?_⟩
   ext a
   simp only[mu,mi,msd]
   tauto
  have h4:=(clc h3).trans card_image_le
  rw[card_product] at h4
  unfold X Y at h4
  rw[cpc,cpc,card_univ,Fintype.card_fin] at h4
  refine (Nat.cast_le.mpr h4).trans ?_
  rw[Nat.cast_mul]
  exact mul_le_mul h1 (by exact_mod_cast Nat.choose_le_pow n l) (by positivity) (by positivity)
 have he:J=∅:=by ext U; simp; exact fun h=> hJ ⟨U,h⟩
 rw[he,card_empty,Nat.cast_zero]
 positivity
lemma L40a_m159 (m r s:ℕ) (hm:s.choose 2≤ m+r)
  (f a:ℝ) (hf:0≤ f) (ha:0≤ a) (h:f*2^m≤2*a):
  f≤4*a*(2:ℝ)^(-d s)*2^r:=by
 unfold d
 rw[rpow_neg L40a_m229,rpow_natCast,←div_eq_mul_inv,
  div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 refine (L40a_m226 (L40a_m228
  L40a_m230 hm) hf).trans ?_
 rw[pow_add,←mul_assoc]
 exact L40a_m225 (by linarith only[ha,h]) (by positivity)
lemma L40a_m161 (s:ℕ):s.choose 2*2+s=s*s:=by
 cases s with
 | zero=> decide
 | succ s=>
  have h:(s+1).choose 2*2=(s+1)*s:=by simpa using Nat.choose_succ_right_eq (s+1) 1
  rw[h]
  ring
lemma L40a_m162 (Z U V:Block n) (F D:Fam n)
  (hf:(pairs Z∩F).card≤1)
  (hd:∀e∈D,e.card=2→ e∈pairs U∪pairs V):
  let r:=(pairs Z∩(F∪D)).card
  r≤1+(Z∩(U∪V)).card.choose 2∧
  r≤1+(Z∩U).card.choose 2+(Z∩V).card.choose 2:=by
 intro r
 have h1:r≤1+(pairs Z∩D).card:=by
  unfold r
  rw[inter_union_distrib_left]
  exact (card_union_le _ _).trans (by omega)
 have h₂:pairs Z∩D⊆pairs (Z∩U)∪pairs (Z∩V):=by
  intro e he
  obtain ⟨hz,h⟩:=mi.mp he
  obtain ⟨hx,hc⟩:=mc.mp hz
  apply mu.mpr
  rcases mu.mp (hd e h hc) with hu | hv
  ·exact Or.inl (mc.mpr
    ⟨Finset.subset_inter hx (mc.mp hu).1,hc⟩)
  exact Or.inr (mc.mpr
   ⟨Finset.subset_inter hx (mc.mp hv).1,hc⟩)
 have h3:pairs Z∩D⊆pairs (Z∩(U∪V)):=by
  intro e he
  apply mc.mpr
  rcases mu.mp (h₂ he) with hu | hv
  ·obtain ⟨hs,hc⟩:=mc.mp hu
   exact ⟨fun a ha=>(mi.mpr
    ⟨(mi.mp (hs ha)).1,mu.mpr
     (Or.inl (mi.mp (hs ha)).2)⟩),hc⟩
  obtain ⟨hs,hc⟩:=mc.mp hv
  exact ⟨fun a ha=>(mi.mpr
   ⟨(mi.mp (hs ha)).1,mu.mpr
    (Or.inr (mi.mp (hs ha)).2)⟩),hc⟩
 have h4:=clc h3
 have h5:=(clc h₂).trans (card_union_le _ _)
 simp only[pairs,cpc] at h4 h5
 change r≤1+(Z.powersetCard 2∩D).card at h1
 omega
lemma L40a_m163 (Z U V:Block n) (h:(U∩V).card≤2):
  (Z∩U).card+(Z∩V).card≤(Z∩(U∪V)).card+2:=by
 have he:=card_union_add_card_inter (Z∩U) (Z∩V)
 have hs:(Z∩U)∩(Z∩V)⊆U∩V:=by
  intro a ha
  simp only[mi] at ha ⊢
  exact ⟨ha.1.2,ha.2.2⟩
 have:=(clc hs).trans h
 rw[inter_union_distrib_left]
 omega
lemma L40a_m164 (Z U V:Block n) (F D:Fam n)
  (hv:(U∩V).card≤2) (hf:(pairs Z∩F).card≤1)
  (hd:∀e∈D,e.card=2→ e∈pairs U∪pairs V):
  (Z∩U).card*(Z\U).card≤(pairs Z\(F∪D)).card+1102*(Z\U).card+1:=by
 let i:=(Z∩U).card
 let l:=(Z\U).card
 have h:l+i=Z.card:=card_sdiff_add_card_inter Z U
 have ht:(Z∩V).card≤ l+2:=by
  have h1:=L40a_m163 Z U V hv
  have h₂:(Z∩(U∪V)).card≤Z.card:=clc inter_subset_left
  unfold i at h
  omega
 have he:=(L40a_m162 Z U V F D hf hd).2
 have hc:=card_sdiff_add_card_inter (pairs Z) (F∪D)
 rw[show (pairs Z).card=Z.card.choose 2 from cpc _ Z,←h] at hc
 have hh:=Nat.choose_le_choose 2 ht
 change (pairs Z∩(F∪D)).card≤1+i.choose 2+(Z∩V).card.choose 2 at he
 change i*l≤_+1102*l+1
 nlinarith only[he,hc,hh,L40a_m161 (l+i),L40a_m161 i,L40a_m161 (l+2)]
lemma L40a_m168 (Z U:Block n) (B:ℕ) (hb:4≤B) (F:Fam n) (h:Z≠U):
  let E:=fun X=>(pairs X\F)∪(if X.card=B then {X} else ∅)
  (Z.card=B→Z∉E U)∧(E Z∩E U⊆pairs (Z∩U))∧
  (¬Disjoint (E Z) (E U)→2≤(Z∩U).card):=by
 intro E
 have he (X e) (hx:e∈E X):e∈pairs X∨e=X∧e.card=B:=by
  rcases mu.mp hx with h | h
  ·exact Or.inl (msd.mp h).1
  split at h
  ·have hh:=Finset.mem_singleton.mp h
   subst e
   exact Or.inr ⟨rfl,by assumption⟩
  exact (Finset.notMem_empty _ h).elim
 have h0 (Z U) (h:Z≠U) (hz:Z.card=B) (hu:Z∈E U):False:=by
  rcases he U Z hu with h' | h'
  ·have:=(mc.mp h').2
   omega
  exact h h'.1
 have h1:E Z∩E U⊆pairs (Z∩U):=by
  intro e he'
  obtain ⟨hz,hu⟩:=mi.mp he'
  rcases he Z e hz with hx | ⟨rfl,hc⟩
  ·rcases he U e hu with hy | ⟨rfl,hc⟩
   ·obtain ⟨hx,hc⟩:=mc.mp hx
    exact mc.mpr ⟨Finset.subset_inter hx
     (mc.mp hy).1,hc⟩
   exact (h0 _ _ h.symm hc hz).elim
  exact (h0 _ _ h hc hu).elim
 refine ⟨h0 _ _ h,h1,?_⟩
 intro had
 obtain ⟨e,hz,hu⟩:=not_disjoint_iff.mp had
 obtain ⟨hs,he⟩:=mc.mp (h1 (mi.mpr ⟨hz,hu⟩))
 exact he.symm.le.trans (clc hs)
lemma L40a_m169 (U:Block n) (B:ℕ) (hb:4≤B) (F:Fam n):
  let E:=(pairs U\F)∪(if U.card=B then {U} else ∅)
  ∀e∈E,e.card=2→ e∈pairs U:=by
 intro E e he hc
 rcases mu.mp he with h | h
 ·exact (msd.mp h).1
 split at h
 ·have:=Finset.mem_singleton.mp h
  subst e
  omega
 exact (Finset.notMem_empty _ h).elim
lemma L40a_m177 (W U V:Block n) (F:Fam n)
  (hU:W⊆U) (hc:U.card=W.card+1) (hw:pairs W⊆F):
  ((pairs U\F)∩pairs V).card≤(W∩V).card:=by
 have h1:(U∩V).card≤(W∩V).card+1:=by
  have h₂:(U∩V)\(W∩V)⊆U\W:=by
   intro a ha
   simp only[msd,mi] at ha ⊢
   tauto
  have h3:=clc h₂
  rw[card_sdiff_of_subset hU,hc,card_sdiff_of_subset
   (show W∩V⊆U∩V from fun a ha=> mi.mpr
    ⟨hU (mi.mp ha).1,(mi.mp ha).2⟩)] at h3
  omega
 have hp (Z Z':Block n) (hz:Z⊆Z'):pairs Z⊆pairs Z':=by
  intro e he
  obtain ⟨hs,hc⟩:=mc.mp he
  exact mc.mpr ⟨hs.trans hz,hc⟩
 have h₂:(pairs U\F)∩pairs V⊆pairs (U∩V)\pairs (W∩V):=by
  intro e he
  obtain ⟨he,hv⟩:=mi.mp he
  obtain ⟨hu,hf⟩:=msd.mp he
  obtain ⟨hu,hc⟩:=mc.mp hu
  exact msd.mpr ⟨mc.mpr ⟨Finset.subset_inter hu
   (mc.mp hv).1,hc⟩,fun h=> hf (hw (hp _ W inter_subset_left h))⟩
 refine (clc h₂).trans ?_
 have hs:W∩V⊆U∩V:=fun a ha=> mi.mpr
  ⟨hU (mi.mp ha).1,(mi.mp ha).2⟩
 rw[card_sdiff_of_subset (hp _ _ hs),pairs,pairs,cpc,
  cpc]
 have hx:=Nat.choose_le_choose 2 h1
 have hy:((W∩V).card+1).choose 2=(W∩V).card+(W∩V).card.choose 2:=by
  simpa using Nat.choose_succ_succ (W∩V).card 1
 omega
lemma L40a_m178 (W V:Block n) (F:Fam n) (hw:pairs W⊆F)
  (hv:(pairs V∩F).card≤1):
  (W∩V).card≤2:=by
 have hs:pairs (W∩V)⊆pairs V∩F:=by
  intro e he
  obtain ⟨h,hc⟩:=mc.mp he
  exact mi.mpr ⟨mc.mpr
   ⟨h.trans inter_subset_right,hc⟩,hw (mc.mpr
    ⟨h.trans inter_subset_left,hc⟩)⟩
 have h:=(clc hs).trans hv
 rw[pairs,cpc] at h
 by_contra he
 have hc:=Nat.choose_le_choose 2 (show 3≤(W∩V).card by omega)
 rw[show Nat.choose 3 2=3 by decide] at hc
 omega
lemma L40a_m179 (P Q:Fam n) (hp:disj P) (hq:disj Q)
  (B:ℕ) (W W':Block n):
  let D:=P.filter (fun U=>U.card=B∧∀V∈Q,4*(U∩V).card≤3*B)∪
   Q.filter (fun V=>V.card=B∧∀U∈P,4*(U∩V).card≤3*B)
  W∈D→W'∈D→W≠W'→4*(W∩W').card≤3*B:=by
 intro D hw hw' hne
 rcases mu.mp hw with h | h<;>
  rcases mu.mp hw' with h' | h'
 ·rw[disjoint_iff_inter_eq_empty.mp
   (hp (mf.mp h).1 (mf.mp h').1 hne)]
  simp
 ·exact (mf.mp h).2.2 W' (mf.mp h').1
 ·rw[Finset.inter_comm]
  exact (mf.mp h).2.2 W' (mf.mp h').1
 rw[disjoint_iff_inter_eq_empty.mp
  (hq (mf.mp h).1 (mf.mp h').1 hne)]
 simp
lemma L40a_m180 (W W' U V:Block n) (F:Fam n) (B:ℕ)
  (h1:W⊆U) (h₂:W'⊆V)
  (h3:W.card=B) (h4:W'.card=B) (h5:U.card=B+1) (h6:V.card=B+1)
  (hw:pairs W⊆F) (hne:U≠V)
  (hc:W≠W'→4*(W∩W').card≤3*B):
  4*((pairs U\F)∩pairs V).card≤3*B+4:=by
 by_cases h:W=W'
 ·subst W'
  have hs:U∩V⊆W:=by
   have h0:W⊆U∩V:=Finset.subset_inter h1 h₂
   have ht:(U∩V).card≤U.card:=clc inter_subset_left
   have ht':(U∩V).card≤B:=by
    by_contra hh
    have he:U∩V=U:=esc inter_subset_left (by omega)
    have he':U∩V=V:=esc inter_subset_right (by omega)
    exact hne (he.symm.trans he')
   exact (esc h0 (by omega)).symm.le
  have he:(pairs U\F)∩pairs V=∅:=by
   ext e
   simp only[mi,msd]
   constructor
   ·rintro ⟨⟨h,h'⟩,he⟩
    obtain ⟨ha,hc⟩:=mc.mp h
    exact (h' (hw (mc.mpr
     ⟨(Finset.subset_inter ha (mc.mp he).1).trans hs,hc⟩))).elim
   exact fun h=>(Finset.notMem_empty _ h).elim
  rw[he]
  simp
 have ht:=L40a_m177 W U V F h1 (by omega) hw
 have he:W∩V⊆(W∩W')∪(V\W'):=by
  intro a ha
  simp only[mi,msd,mu] at ha ⊢
  tauto
 have h7:=(clc he).trans (card_union_le _ _)
 rw[card_sdiff_of_subset h₂] at h7
 have:=hc h
 omega
lemma L40a_m186 (H P:Fam n) (A:ℕ)
  (hH:regular n A H) (hp:disj P) (ha:admissS H P):
  let M:=H∪P
  (∀a,(M.filter (fun U=> a∈U)).card≤1101)∧
  (∀U∈M,∀V∈M,U≠V→(U∩V).card≤1):=by
 intro M
 have hx (U) (hu:U∈P) (V) (hv:V∈H):(U∩V).card≤1:=by
  refine le_trans ?_ ((ha U hu).2 V hv)
  apply clc
  intro a h
  obtain ⟨h0,h1⟩:=mi.mp h
  exact mi.mpr ⟨h0,mbu.mpr
   ⟨V,mf.mpr ⟨hv,Relation.ReflTransGen.refl⟩,h1⟩⟩
 constructor
 ·intro a
  let L1:=fun T:Fam n=>T.filter (fun U=> a∈U)
  have hH0:(L1 H).card≤1100:=by
   by_cases h:(L1 H).Nonempty
   ·obtain ⟨U,hU⟩:=h
    obtain ⟨hu,hau⟩:=mf.mp hU
    have hsub:L1 H⊆component H U:=by
     intro V hV
     obtain ⟨hv,hav⟩:=mf.mp hV
     exact mf.mpr ⟨hv,Relation.ReflTransGen.single
      ⟨hu,hv,not_disjoint_iff.mpr ⟨a,hau,hav⟩⟩⟩
    exact (clc hsub).trans (hH.2.1 U hu).2
   simp[not_nonempty_iff_eq_empty.mp h]
  have h0 (T:Fam n) (hT:disj T):(L1 T).card≤1:=by
   apply card_le_one.mpr
   intro U hU V hV
   obtain ⟨hu,ha⟩:=mf.mp hU
   obtain ⟨hv,hb⟩:=mf.mp hV
   by_contra hne
   exact Finset.disjoint_left.mp (hT hu hv hne) ha hb
  have he:L1 M=L1 H∪L1 P:=by simp only[M,L1,filter_union]
  change (L1 M).card≤_
  rw[he]
  have h1:=h0 P hp
  exact (card_union_le _ _).trans (by omega)
 intro U hu V hv hne
 rcases mu.mp hu with h | h<;>
  rcases mu.mp hv with h' | h'
 ·exact hH.2.2 _ h _ h' hne
 ·rw[Finset.inter_comm]
  exact hx _ h' _ h
 ·exact hx _ h _ h'
 rw[disjoint_iff_inter_eq_empty.mp (hp h h' hne)]
 simp
lemma L40a_m187 (M:Fam n) (X:Block n→Block n) (k:ℕ)
  (hm:∀a,(M.filter (fun U=> a∈X U)).card≤ k) (Y:Block n):
  (∑U∈M,(Y∩X U).card)≤Y.card*k:=by
 have he (U):(Y∩X U).card=∑a∈Y,if a∈X U then 1 else 0:=by
  have h:Y.filter (fun a=> a∈X U)=Y∩X U:=by ext; simp
  rw[←sum_filter,h]
  simp
 simp only[he]
 rw[sum_comm]
 calc
  _≤∑_a∈Y,k:=by
   apply sls
   intro a _
   rw[←sum_filter]
   simpa using hm a
  _=_:=by simp
lemma L40a_m188 (H P:Fam n) (A:ℕ)
  (hH:regular n A H) (hp:disj P) (ha:admissS H P):
  let M:=H∪P
  ∃X:Block n→Block n,(∀U∈M,X U⊆U∧(U\X U).card≤1100)∧
   (∀a,(M.filter (fun U=> a∈X U)).card≤1):=by
 intro M
 let X:=fun U=> if U∈H then U\unionV (H.erase U) else U\unionV H
 refine ⟨X,?_,?_⟩
 ·intro U hu
  by_cases h:U∈H
  ·unfold X
   rw[if_pos h]
   refine ⟨sdiff_subset,?_⟩
   let N:=(component H U).erase U
   have hs:U\(U\unionV (H.erase U))⊆N.biUnion (fun V=>U∩V):=by
    intro a h'
    obtain ⟨ha,hb⟩:=msd.mp h'
    have hc:a∈unionV (H.erase U):=by
     by_contra h0
     exact hb (msd.mpr ⟨ha,h0⟩)
    obtain ⟨V,hv,hv'⟩:=mbu.mp hc
    obtain ⟨hne,hV⟩:=mem_erase.mp hv
    have he:¬Disjoint U V:=not_disjoint_iff.mpr ⟨a,ha,hv'⟩
    have hm:V∈component H U:=mf.mpr
     ⟨hV,Relation.ReflTransGen.single ⟨h,hV,he⟩⟩
    exact mbu.mpr ⟨V,mem_erase.mpr
     ⟨hne,hm⟩,mi.mpr ⟨ha,hv'⟩⟩
   refine (clc hs).trans (card_biUnion_le.trans ?_)
   calc
    _≤∑_V∈N,1:=by
     apply sls
     intro V hv
     obtain ⟨hne,hv⟩:=mem_erase.mp hv
     exact hH.2.2 _ h _ (mf.mp hv).1 hne.symm
    _=N.card:=by simp
    _≤1100:=(clc (erase_subset _ _)).trans (hH.2.1 _ h).2
  unfold X
  rw[if_neg h]
  have he:U\(U\unionV H)=U∩unionV H:=by
   ext
   simp only[msd,mi]
   tauto
  rw[he]
  exact ⟨sdiff_subset,(ha U ((mu.mp hu).resolve_left h)).1⟩
 intro a
 apply card_le_one.mpr
 intro U hu V hv
 obtain ⟨hU,h1⟩:=mf.mp hu
 obtain ⟨hV,h₂⟩:=mf.mp hv
 by_contra hne
 unfold X at h1 h₂
 split at h1<;> split at h₂
 ·rename_i h h'
  exact (msd.mp h1).2 (mbu.mpr
   ⟨V,mem_erase.mpr ⟨fun h=> hne h.symm,h'⟩,(msd.mp h₂).1⟩)
 ·rename_i h h'
  exact (msd.mp h₂).2 (mbu.mpr
   ⟨U,h,(msd.mp h1).1⟩)
 ·rename_i h h'
  exact (msd.mp h1).2 (mbu.mpr
   ⟨V,h',(msd.mp h₂).1⟩)
 rename_i h h'
 exact Finset.disjoint_left.mp (hp ((mu.mp hU).resolve_left h)
  ((mu.mp hV).resolve_left h') hne)
  (msd.mp h1).1 (msd.mp h₂).1
lemma L40a_m189 (M:Fam n) (Z:Block n):
  (pairs Z∩inside M).card≤∑U∈M,(Z∩U).card.choose 2:=by
 have hs:pairs Z∩inside M⊆M.biUnion (fun U=> pairs (Z∩U)):=by
  intro e he
  obtain ⟨hz,h⟩:=mi.mp he
  obtain ⟨U,hu,h'⟩:=mbu.mp h
  obtain ⟨hs,hc⟩:=mc.mp hz
  exact mbu.mpr ⟨U,hu,mc.mpr
   ⟨Finset.subset_inter hs (mc.mp h').1,hc⟩⟩
 refine (clc hs).trans (card_biUnion_le.trans ?_)
 simp[pairs,cpc]
lemma L40a_m190 (M:Fam n) (Z:Block n):
  let N:=fun C:Block n=>C.biUnion (fun a=> unionV (M.filter (fun U=> a∈U)))
  ∃C⊆Z,Z\C⊆N C∧∀U∈M,(C∩U).card≤1:=by
 intro N
 induction Z using Finset.induction_on with
 | empty=> exact ⟨∅,by simp,by simp,by simp⟩
 | @insert a Z ha ih=>
  obtain ⟨C,hc,hN,hi⟩:=ih
  by_cases h:a∈N C
  ·refine ⟨C,hc.trans (subset_insert _ _),?_,hi⟩
   intro b hb
   obtain ⟨h1,h₂⟩:=msd.mp hb
   rcases Finset.mem_insert.mp h1 with rfl|h0
   ·exact h
   exact hN (msd.mpr ⟨h0,h₂⟩)
  refine ⟨insert a C,insert_subset_iff.mpr
   ⟨mem_insert_self _ _,hc.trans (subset_insert _ _)⟩,?_,?_⟩
  ·intro b hb
   obtain ⟨h1,h₂⟩:=msd.mp hb
   rw[Finset.mem_insert] at h1 h₂
   have hb':=hN (msd.mpr
    ⟨h1.resolve_left (fun h=> h₂ (Or.inl h)),fun h=> h₂ (Or.inr h)⟩)
   obtain ⟨x,hx,hx'⟩:=mbu.mp hb'
   exact mbu.mpr ⟨x,mem_insert_of_mem hx,hx'⟩
  intro U hu
  by_cases h1:a∈U
  ·have h0:insert a C∩U⊆{a}:=by
    intro b hb
    obtain ⟨hc,hb⟩:=mi.mp hb
    rcases Finset.mem_insert.mp hc with rfl|hc
    ·simp
    exact (h (mbu.mpr ⟨b,hc,mbu.mpr
     ⟨U,mf.mpr ⟨hu,hb⟩,h1⟩⟩)).elim
   simpa using clc h0
  refine le_trans (clc ?_) (hi U hu)
  intro b hb
  obtain ⟨hc,hb⟩:=mi.mp hb
  exact mi.mpr ⟨(Finset.mem_insert.mp hc).resolve_left
   (fun he=> h1 (he ▸ hb)),hb⟩
lemma L40a_m191 (M:Fam n) (A:ℕ)
  (hc:∀U∈M,U.card≤A) (hm:∀a,(M.filter (fun U=> a∈U)).card≤1101)
  (C:Block n) (hC:C.card≤A):
  (C.biUnion (fun a=> unionV (M.filter (fun U=> a∈U)))).card≤1101*A^2:=by
 have h (a):(unionV (M.filter (fun U=> a∈U))).card≤1101*A:=by
  refine card_biUnion_le.trans ?_
  calc
   _≤∑_U∈M.filter (fun U=> a∈U),A:=
    sls fun U hu=> hc U (mf.mp hu).1
   _=(M.filter (fun U=> a∈U)).card*A:=by simp
   _≤_:=Nat.mul_le_mul_right _ (hm a)
 refine card_biUnion_le.trans ?_
 calc
  _≤∑_a∈C,1101*A:=sls fun a _=> h a
  _=C.card*(1101*A):=by simp
  _≤A*(1101*A):=Nat.mul_le_mul_right _ hC
  _=_:=by ring
lemma L40a_m192 (Z C U X:Block n) (hc:(C∩U).card≤1)
  (hx:X⊆U) (hx':(U\X).card≤1100):
  let y:=((Z\C)∩U).card
  let z:=((Z\C)∩X).card
  z≤ y∧y≤ z+1100∧(Z∩U).card≤ y+1:=by
 intro y z
 have hs:(Z\C)∩X⊆(Z\C)∩U:=by
  intro a ha
  obtain ⟨ha,hb⟩:=mi.mp ha
  exact mi.mpr ⟨ha,hx hb⟩
 have h1:(Z\C)∩U⊆((Z\C)∩X)∪(U\X):=by
  intro a ha
  simp only[mi,mu,msd] at ha ⊢
  tauto
 have h₂:Z∩U⊆((Z\C)∩U)∪(C∩U):=by
  intro a ha
  simp only[mi,mu,msd] at ha ⊢
  tauto
 have h3:=(clc h1).trans (card_union_le _ _)
 have h4:=(clc h₂).trans (card_union_le _ _)
 exact ⟨clc hs,by unfold y z; omega,by unfold y; omega⟩
lemma L40a_m193 (_hn:cutoff≤ n) (y z t:ℕ)
  (hy:z≤ y) (hy':y≤ z+1100) (ht:t≤ y+1) (hz:(z:ℝ)≤(3/2)*L n):
  (t.choose 2:ℝ)≤(3/4)*L n*z+1101*y:=by
 have he:((y+1).choose 2:ℝ)*2=((y:ℝ)+1)*y:=by
  exact_mod_cast (show (y+1).choose 2*2=(y+1)*y by simpa using Nat.choose_succ_right_eq (y+1) 1)
 have h1:(z:ℝ)≤ y:=mod_cast hy
 have h₂:(y:ℝ)≤(z:ℝ)+1100:=mod_cast hy'
 have h3:=L40a_m225 hz (Nat.cast_nonneg (α:=ℝ) z)
 have h4:=L40a_m225 h₂ (Nat.cast_nonneg (α:=ℝ) y)
 have h5:=L40a_m225 h₂ (Nat.cast_nonneg (α:=ℝ) z)
 refine (Nat.cast_le.mpr (Nat.choose_le_choose 2 ht)).trans ?_
 linarith only[h1,h3,h4,h5,he,Nat.cast_nonneg (α:=ℝ) y]
lemma L40a_m195 (M:Fam n) (Y:Block n)
  (hm:∀U∈M,∀V∈M,U≠V→(U∩V).card≤1):
  (∑U∈M,(Y∩U).card.choose 2)≤Y.card.choose 2:=by
 let t:=fun U=> pairs (Y∩U)
 have hd:(M:Set (Block n)).PairwiseDisjoint t:=by
  intro U hu V hv he
  apply Finset.disjoint_left.mpr
  intro e h1 h₂
  obtain ⟨h1,hc⟩:=mc.mp h1
  obtain ⟨h₂,_⟩:=mc.mp h₂
  have hs:e⊆U∩V:=Finset.subset_inter (h1.trans inter_subset_right)
   (h₂.trans inter_subset_right)
  have hx:=(clc hs).trans (hm U hu V hv he)
  omega
 have hs:M.biUnion t⊆pairs Y:=by
  intro e he
  obtain ⟨U,hu,h⟩:=mbu.mp he
  obtain ⟨h,hc⟩:=mc.mp h
  exact mc.mpr ⟨h.trans inter_subset_left,hc⟩
 have h:=clc hs
 rw[card_biUnion hd] at h
 simpa only[t,pairs,cpc] using h
lemma L40a_m196 (M:Fam n) (Z D:Block n) (hd:D∈M)
  (hm:∀a,(M.filter (fun U=> a∈U)).card≤1101)
  (hm':∀U∈M,∀V∈M,U≠V→(U∩V).card≤1):
  (Z∩D).card*(Z\D).card≤(pairs Z\inside M).card+1102*(Z\D).card+1:=by
 let i:=(Z∩D).card
 let Y:=Z\D
 let l:=Y.card
 have h1 (U) (hu:U∈M):(Z∩U).card.choose 2≤
   (if U=D then i.choose 2 else 0)+(Y∩U).card.choose 2+(Y∩U).card:=by
  by_cases h:U=D
  ·subst U
   rw[if_pos rfl]
   unfold i
   omega
  rw[if_neg h,zero_add]
  have he:Z∩U⊆(Y∩U)∪(U∩D):=by
   intro a ha
   simp only[Y,mi,mu,msd] at ha ⊢
   tauto
  have ht:=(clc he).trans (card_union_le _ _)
  have hh:=hm' U hu D hd h
  refine (Nat.choose_le_choose 2 (by omega:(Z∩U).card≤(Y∩U).card+1)).trans ?_
  exact le_of_eq (by simpa [add_comm] using Nat.choose_succ_succ (Y∩U).card 1)
 have h₂:=(L40a_m189 M Z).trans (sls h1)
 rw[sum_add_distrib,sum_add_distrib] at h₂
 have he:(∑U∈M,if U=D then i.choose 2 else 0)=i.choose 2:=by simp[hd]
 rw[he] at h₂
 have h3:(∑U∈M,(Y∩U).card.choose 2)≤ l.choose 2:=L40a_m195 M Y hm'
 have h4:(∑U∈M,(Y∩U).card)≤ l*1101:=L40a_m187 M id 1101 hm Y
 have h5:l+i=Z.card:=card_sdiff_add_card_inter Z D
 have h6:=card_sdiff_add_card_inter (pairs Z) (inside M)
 rw[show (pairs Z).card=Z.card.choose 2 from cpc _ Z,←h5] at h6
 change i*l≤_+1102*l+1
 nlinarith only[h₂,h3,h4,h6,L40a_m161 (l+i),L40a_m161 l,L40a_m161 i]
lemma L40a_m203 {ι:Type} (J:Finset ι) (H P:Fam n)
  (G:Block n→ι→Prop) [DecidableRel G] (f:ι→ℝ)
  (hf:∀Z∈J,0≤ f Z) (a b c:ℝ)
  (ha:(∑Z∈J with ∀D∈H∪P,¬G D Z,f Z)≤ a)
  (hb:∀D∈H,(∑Z∈J with G D Z,f Z)≤ b)
  (hc:∀D∈P,(∑Z∈J with G D Z,f Z)≤ c):
  (∑Z∈J,f Z)≤ a+H.card*b+P.card*c:=by
 have h (M:Fam n) (d:ℝ) (hd:∀D∈M,(∑Z∈J with G D Z,f Z)≤ d):
   (∑Z∈J,∑D∈M,if G D Z then f Z else 0)≤M.card*d:=by
  rw[sum_comm]
  have h:=sls hd
  rw[sum_const,nsmul_eq_mul] at h
  simp only[sum_filter] at h
  exact h
 refine le_trans ?_ (add_le_add (add_le_add ha (h H b hb)) (h P c hc))
 rw[sum_filter,←sum_add_distrib,←sum_add_distrib]
 apply sls
 intro Z hz
 have h1 (M:Fam n) (D) (_:D∈M):
   0≤ if G D Z then f Z else 0:=by split; exact hf Z hz; exact le_rfl
 have h₂:=sum_nonneg (h1 H)
 have h3:=sum_nonneg (h1 P)
 split
 ·linarith only[h₂,h3]
 rename_i he
 push Not at he
 obtain ⟨D,hd,hz⟩:=he
 rcases mu.mp hd with hd|hd
 ·have ht:=single_le_sum (h1 H) hd
  rw[if_pos hz] at ht
  linarith only[ht,h3]
 have ht:=single_le_sum (h1 P) hd
 rw[if_pos hz] at ht
 linarith only[ht,h₂]
section
variable (hn:cutoff≤ n)
include hn
lemma L40a_m13:
  (1:ℝ)< n∧10^60≤ log n:=by
 let f:ℕ→ℕ:=fun m=>2^m
 have grow (i:ℕ):10000≤ f^[i] 10000:=by
  induction i with
  | zero=> exact le_rfl
  | succ i hi=>
   rw[Function.iterate_succ_apply']
   exact hi.trans Nat.lt_two_pow_self.le
 have start (m:ℕ) (hm:2^220≤ m) (h:2^m≤ n):
   (1:ℝ)< n∧10^60≤ log n:=by
  have hm':(2:ℝ)^220≤ m:=mod_cast hm
  have h':(2:ℝ)^m≤ n:=mod_cast h
  have hb:=log_le_log (by positivity) h'
  rw[log_pow] at hb
  have hlog:10^60≤ log n:=by
   have hh:=L40a_m244
   linarith only[hb,mul_le_mul hm' hh (by positivity) (by positivity)]
  have ht:1< n:=by
   have hm0:1≤ m:=by
    exact le_trans (show 1≤(2:ℕ)^220 from one_le_pow₀ (by decide)) hm
   exact (hm0.trans_lt Nat.lt_two_pow_self).trans_le h
  exact ⟨by exact_mod_cast ht,hlog⟩
 change f^[4+1] 10000≤ n at hn
 rw[Function.iterate_succ_apply'] at hn
 apply start (f^[4] 10000) _ hn
 rw[Function.iterate_succ_apply']
 exact Nat.pow_le_pow_right (by decide) ((show 220≤10000 by decide).trans (grow 3))
lemma L40a_m15:
  (L n)^10000000≤ powN n (1/1000000)∧
  (powN n (1/1000000))^1000*powN n (-1/250)≤ eps n/100:=by
 obtain ⟨hn1,hn2⟩:=L40a_m13 hn
 have hp:=zero_lt_one.trans hn1
 have hl:=log_pos hn1
 have hL:log n≤L n:=by
  have h:=L40a_m243
  have h':=L40a_m242
  exact (le_div_iff₀ h').mpr (mul_le_of_le_one_right hl.le h.le)
 have h0:1≤L n:=by linarith only[hL,hn2]
 have h1:(L n)^10000000≤ powN n (1/1000000):=L40a_m14 hn2 hn1
 refine ⟨h1,?_⟩
 have h₂:10000*log n≤ powN n (1/1000000):=by
  calc
   _≤(L n)^2:=by
    rw[sq]
    exact mul_le_mul (by linarith only[hL,hn2]) hL hl.le (by linarith only[h0])
   _≤(L n)^10000000:=L40a_m228 h0 (by decide)
   _≤_:=h1
 have hmin:1/log n≤1/100:=by
  apply (div_le_iff₀ hl).mpr
  linarith only[hn2]
 unfold eps err
 rw[min_eq_right hmin]
 have heq:1/log n/100/100=1/(10000*log n):=by
  field_simp
  ring
 rw[heq]
 apply (le_div_iff₀ (by positivity:0<10000*log n)).mpr
 refine (L40a_m226 h₂ (by unfold powN; positivity)).trans ?_
 unfold powN
 rw[←rpow_mul_natCast hp.le,←rpow_add hp,←rpow_add hp]
 have ha:=rpow_le_rpow_of_exponent_le (x:=(n:ℝ)) hn1.le
  (show (1:ℝ)/1000000*↑(1000:ℕ)+(-1/250)+1/1000000≤0 by norm_num)
 rwa [rpow_zero] at ha
lemma L40a_m40:
  1<(n:ℝ)∧10000≤L n∧0< d n∧d n≤(n:ℝ)^2∧
  0≤ eps n∧eps n≤1/10000:=by
 obtain ⟨hn1,hn2⟩:=L40a_m13 hn
 have hy:=L40a_m242
 have h₂:2≤ n:=(show 1< n by exact_mod_cast hn1)
 refine ⟨hn1,(le_div_iff₀ hy).mpr ?_,?_,?_,div_nonneg (L11 n) (by norm_num),?_⟩
 ·linarith only[hn2,log_two_lt_d9]
 ·exact Nat.cast_pos.mpr (Nat.choose_pos h₂)
 ·unfold d
  exact_mod_cast Nat.choose_le_pow n 2
 ·unfold eps
  linarith only[show err n≤1/100 from min_le_left _ _]
lemma L40a_m41 {A:ℕ} {x:ℝ} (h:Sparse n A x):
  5≤A∧(A:ℝ)≤3*L n∧nu n A≤ n:=by
 obtain ⟨hn1,hl,_⟩:=L40a_m40 hn
 have hl1:=L40a_m215 hl
 have h₂:=L40a_m244
 have h₂':0< log 2:=L40a_m242
 have ht:0≤ log (L n)/log 2:=div_nonneg (log_nonneg hl1) h₂'.le
 have hb:log (L n)/log 2≤L n/2:=by
  have hs:=log_le_sub_one_of_pos (div_pos (L40a_m214 hl)
   (by positivity:(0:ℝ)<10))
  rw[log_div (L40a_m214 hl).ne' (by positivity:(10:ℝ)≠0)] at hs
  apply (div_le_iff₀ h₂').mpr
  have hy:=L40a_m226 h₂ (L40a_m214 hl).le
  linarith only[hs,hy,hl,log_le_sub_one_of_pos (by positivity:(0:ℝ)<10)]
 have hg:=abs_le.mp h.1
 unfold g at hg
 have he:2*log (L n)/log 2=2*(log (L n)/log 2):=by ring
 constructor
 ·have ha:5≤(A:ℝ):=by linarith only[hg,he,hb,hl]
  exact_mod_cast ha
 constructor
 ·linarith only[hg,he,ht,hl]
 rw[h.2.1]
 unfold powN
 have hm:=rpow_le_rpow_of_exponent_le hn1.le
  (show x≤1 by linarith only[h.2.2.2])
 rwa [rpow_one] at hm
lemma L40a_m42:
  let T:=powN n (1/1000000)
  10000≤T∧(L n)^10≤T∧T≤(n:ℝ)∧
  16*T^3/(n:ℝ)≤ eps n/100:=by
 intro T
 obtain ⟨hn1,hL,_⟩:=L40a_m40 hn
 have hL1:=L40a_m215 hL
 obtain ⟨h0,h1⟩:=L40a_m15 hn
 have ht:10000≤T:=by
  have hz:=L40a_m228 hL1 (show 1≤10000000 by decide)
  rw[pow_one] at hz
  exact hL.trans (hz.trans h0)
 have hp:=zero_lt_one.trans hn1
 refine ⟨ht,(L40a_m228 hL1 (by decide:10≤10000000)).trans h0,?_,?_⟩
 ·have hb:=rpow_le_rpow_of_exponent_le hn1.le
   (by norm_num:(1:ℝ)/1000000≤1)
  rwa [rpow_one] at hb
 have ht1:=L40a_m215 ht
 have ht0:=L40a_m214 ht
 have hq:16*T^3≤T^1000:=L40a_m250 ht (by norm_num) (by decide)
 have hr:=L40a_m251 hn1
 rw[div_eq_mul_inv,←one_div]
 exact (mul_le_mul hq hr (by positivity) (by positivity)).trans h1
lemma L40a_m43 (f h c:ℝ)
  (hf:0≤ f) (hf':f≤ d n)
  (hf'':f≤4*n*((3*L n)^2)) (hh:|h|≤(L n)^10/n):
  |(c+h*(f-d n/2)+(d n-f)*log ((exp h+1)/2)) -
   (h*f/2+d n*h^2/8+c)|≤ eps n/800:=by
 let T:=powN n (1/1000000)
 obtain ⟨hn1,hL,hd,hd',_⟩:=L40a_m40 hn
 obtain ⟨ht,hL',ht',he⟩:=L40a_m42 hn
 have hp:=zero_lt_one.trans hn1
 have hL1:=L40a_m215 hL
 have hh':|h|≤T/n:=hh.trans (L40a_m227 hL' hp.le)
 have hh0:|h|≤1:=hh'.trans (by rw[div_le_iff₀ hp,one_mul]; exact ht')
 have hf0:f≤ n*T:=by
  have h1:=L40a_m228 hL1 (by decide:3≤10)
  have h₂:36*(L n)^2≤(L n)^3:=by
   linarith only[L40a_m225 (by linarith only[hL]:36≤L n)
    (sq_nonneg (L n))]
  have h3:36*(L n)^2≤T:=h₂.trans (h1.trans hL')
  linarith only[hf'',L40a_m226 h3 hp.le]
 refine (L40a_m37 f (d n) c h hf hf' hh0).trans ?_
 have ht0:0<T:=by unfold T powN; positivity
 have h₂:=mul_le_mul hf0 (pow_le_pow_left₀ (abs_nonneg h) hh' 2)
  (sq_nonneg _) (by positivity)
 rw[sq_abs] at h₂
 have h3:=mul_le_mul hd' (pow_le_pow_left₀ (abs_nonneg h) hh' 3)
  (by positivity) (sq_nonneg _)
 have he':16*T^3/(n:ℝ)≤ eps n/100:=he
 have hx:(n:ℝ)*T*(T/n)^2+(n:ℝ)^2*(T/n)^3=2*T^3/n:=by
  field_simp
  ring
 linarith only[h₂,h3,he',hx,show 16*T^3/n=8*(2*T^3/n) by ring]
lemma L40a_m55 {k:ℕ} (hk:k≤999):
  let T:=powN n (1/1000000)
  100*T^k/(n:ℝ)≤ eps n/800:=by
 intro T
 obtain ⟨hn1,_⟩:=L40a_m40 hn
 obtain ⟨h1,_⟩:=L40a_m42 hn
 have ht:10000≤T:=h1
 have ht1:=L40a_m215 ht
 have ht0:=L40a_m214 ht
 have hp:=zero_lt_one.trans hn1
 have hq:800*T^k≤T^1000:=L40a_m250 ht (by norm_num) (Nat.succ_le_succ hk)
 have hr:=L40a_m251 hn1
 have hv:800*T^k*(1/(n:ℝ))≤ eps n/100:=
  (mul_le_mul hq hr (by positivity) (by positivity)).trans (L40a_m15 hn).2
 rw[div_eq_mul_inv]
 rw[one_div] at hv
 linarith only[hv]
lemma L40a_m73 (D D0:ℝ)
  (hD:D-D0≤ eps n/800)
  (hD0:D0≤3*(powN n (1/1000000))^6):
  let W:=powN n (1/1000000)
  let t:=(W+1)*(40*W^3/n)
  0≤ t∧t≤1/4∧t*D≤ eps n/800:=by
 intro W t
 obtain ⟨hn1,_,_,_,_,he⟩:=L40a_m40 hn
 have ht:10000≤W:=(L40a_m42 hn).1
 have hw:=L40a_m215 ht
 have hw':=L40a_m214 ht
 have hp:=zero_lt_one.trans hn1
 have ht0:0≤ t:=by unfold t; positivity
 have ht':t≤80*W^4/n:=by
  calc
   _≤2*W*(40*W^3/n):=
    L40a_m225 (by linarith only[hw]) (by positivity)
   _=_:=by ring
 have hs:100*W^4/n≤ eps n/800:=L40a_m55 hn (by decide:4≤999)
 have hm:t≤100*W^4/n:=ht'.trans
  (L40a_m227 (L40a_m225 (by norm_num) (by positivity)) hp.le)
 refine ⟨ht0,by linarith only[hm,hs,he],?_⟩
 have h:D≤4*W^6:=by
  change D0≤3*W^6 at hD0
  linarith only[hD,hD0,he,one_le_pow₀ (n:=6) hw]
 calc
  _≤ t*(4*W^6):=L40a_m226 h ht0
  _≤(80*W^4/n)*(4*W^6):=L40a_m225 ht' (by positivity)
  _=(320*W^10)/n:=by ring
  _≤(100*W^11)/n:=by
   apply L40a_m227 _ hp.le
   linarith only[L40a_m225 (by linarith only[ht]:320≤100*W)
    (by positivity:0≤W^10)]
  _≤_:=L40a_m55 hn (by decide:11≤999)
lemma L40a_m112 (a b c a' b' c':ℝ)
  (ha:|a-a'|≤(powN n (1/1000000))^14*powN n (-1/250))
  (hb:|b-b'|≤(powN n (1/1000000))^16*powN n (-1/250))
  (hc:|c-c'|≤4*(powN n (1/1000000))^4/n):
  |a+b+c-(a'+b'+c')|≤ eps n/800:=by
 let W:=powN n (1/1000000)
 let u:=powN n (-1/250)
 have ht:10000≤W:=(L40a_m42 hn).1
 have hw:=L40a_m215 ht
 have hn1:=(L40a_m40 hn).1
 have hp:=zero_lt_one.trans hn1
 have hu:1/(n:ℝ)≤ u:=by
  have hr:=rpow_le_rpow_of_exponent_le hn1.le
   (show (-1:ℝ)≤-1/250 by norm_num)
  rw[rpow_neg_one,←one_div] at hr
  exact hr
 have hu0:0≤ u:=(show 0≤1/(n:ℝ) by positivity).trans hu
 have h0:4*W^4/n≤4*W^4*u:=by
  rw[div_eq_mul_inv,←one_div]
  exact L40a_m226 hu (by positivity)
 have h1:W^14*u+W^16*u+4*W^4*u≤ eps n/800:=by
  have h₂:W^1000*u≤ eps n/100:=(L40a_m15 hn).2
  have h3:8*(W^14+W^16+4*W^4)≤W^1000:=by
   rw[show W^1000=W^999*W by rw[←pow_succ]]
   linarith only[L40a_m228 hw (show 14≤999 by decide),
    L40a_m228 hw (show 16≤999 by decide),
    L40a_m228 hw (show 4≤999 by decide),
    L40a_m226 ht (by positivity:0≤W^999),show 0≤W^999 by positivity]
  linarith only[L40a_m225 h3 hu0,h₂]
 change |a-a'|≤W^14*u at ha
 change |b-b'|≤W^16*u at hb
 change |c-c'|≤4*W^4/n at hc
 rw[abs_le] at ha hb hc ⊢
 constructor<;> linarith only[ha,hb,hc,h0,h1]
lemma L40a_m150:
  let W:=powN n (1/1000000)
  2^(500000:ℕ)≤W∧(2:ℝ)^(L n)=n∧W=(2:ℝ)^(L n/1000000):=by
 intro W
 have hL:=(L40a_m40 hn).2.1
 have hn0:=zero_lt_one.trans (L40a_m40 hn).1
 have he:(2:ℝ)^(L n)=n:=rpow_logb L40a_m231 one_lt_two.ne' hn0
 refine ⟨?_,he,?_⟩
 ·exact (pow_le_pow_left₀ L40a_m229 (by linarith only[hL]:2≤L n) 500000).trans
   ((L40a_m228 (L40a_m215 hL) (by decide:500000≤10000000)).trans
   (L40a_m15 hn).1)
 rw[show L n/1000000=L n*(1/1000000) by ring,rpow_mul L40a_m229,he]
 rfl
lemma L40a_m151 (i k r:ℕ)
  (hk:k≤3) (hi:k≤ i)
  (hr:i<20→ r≤500000)
  (hr':20≤ i→(r:ℝ)≤(4/5)*L n*i):
  let W:=powN n (1/1000000)
  (W^4)^i*(2:ℝ)^r*(n:ℝ)^k≤W^13*(n:ℝ)^i:=by
 intro W
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw1:=L40a_m215 hw
 have hw0:=L40a_m214 hw
 have hl:=(L40a_m40 hn).2.1
 have hl0:0≤L n:=(L40a_m214 hl).le
 obtain ⟨hW,hL,hW'⟩:=L40a_m150 hn
 change W=_ at hW'
 by_cases hs:i<20
 ·have h:(2:ℝ)^r≤W:=(L40a_m228 L40a_m230 (hr hs)).trans hW
  have he:(W^4)^i*(2:ℝ)^r≤W^(4*i+1):=by
   rw[pow_succ W (4*i),pow_mul W 4 i]
   exact L40a_m226 h (by positivity)
  rcases (show k=i∨k< i by omega) with heq | hlt
  ·subst i
   exact L40a_m225
    (he.trans (L40a_m228 hw1 (by omega:4*k+1≤13))) (by positivity)
  have hw2:W^(4*i+1)≤(n:ℝ):=by
   refine (L40a_m228 hw1 (by omega:4*i+1≤1000000)).trans ?_
   unfold W powN
   rw[←rpow_mul_natCast (by positivity:0≤(n:ℝ))]
   norm_num
  calc
   _≤(n:ℝ)*(n:ℝ)^k:=L40a_m225 (he.trans hw2) (by positivity)
   _=(n:ℝ)^(k+1):=by rw[pow_succ']
   _≤(n:ℝ)^i:=L40a_m228 (L40a_m40 hn).1.le hlt
   _≤_:=le_mul_of_one_le_left (by positivity) (one_le_pow₀ hw1)
 have hir:(20:ℝ)≤ i:=by exact_mod_cast (show 20≤ i by omega)
 have hkr:(k:ℝ)≤3:=mod_cast hk
 have h0:=L40a_m231
 refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hw1))
 rw[hW',←hL,←pow_mul,←rpow_mul_natCast h0.le,←rpow_natCast (2:ℝ) r,
  ←rpow_mul_natCast h0.le,←rpow_mul_natCast h0.le,
  ←rpow_add h0,←rpow_add h0]
 apply rpow_le_rpow_of_exponent_le L40a_m230
 push_cast
 linarith only[hr' (by omega),L40a_m226 hir hl0,
  L40a_m226 hkr hl0,hl0]
lemma L40a_m154
  (J:Fam n) (s k:ℕ) (hk:k≤3)
  (hs:(s:ℝ)≤(n:ℝ)/2) (hw':(s:ℝ)≤ powN n (1/1000000))
  (f:Block n→ℝ) (a:ℝ) (ha:0≤ a)
  (N:Block n→Block n)
  (hd:∀C:Block n,C.card≤ s→((N C).card:ℝ)≤(powN n (1/1000000))^2)
  (hj:∀U∈J,U.card=s∧
   ∃C⊆U,U\C⊆N C∧k≤(U\C).card∧
    ∃r:ℕ,f U≤4*a*(2:ℝ)^(-d s)*2^r∧
     ((U\C).card<20→ r≤500000)∧
     (20≤(U\C).card→(r:ℝ)≤(4/5)*L n*(U\C).card)):
  let W:=powN n (1/1000000)
  (∑U∈J,f U)≤W^15*(a*nu n s/(n:ℝ)^k):=by
 intro W
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw0:=L40a_m214 hw
 have hn0:=zero_lt_one.trans (L40a_m40 hn).1
 have h0 (U) (hu:U∈J):=(hj U hu).2
 choose! C hc using h0
 have hC (U) (hu:U∈J):=(hc U hu).1
 have hN (U) (hu:U∈J):=(hc U hu).2.1
 have hK (U) (hu:U∈J):=(hc U hu).2.2.1
 have hr (U) (hu:U∈J):=(hc U hu).2.2.2
 let g:=fun U=>(U\C U).card
 have hg (U) (hu:U∈J):g U∈Finset.range (s+1):=by
  have h:g U≤U.card:=clc sdiff_subset
  rw[(hj U hu).1] at h
  exact Finset.mem_range.mpr (by omega)
 let b:=4*a*(2:ℝ)^(-d s)
 have hb:0≤ b:=by unfold b; positivity
 have hi (i) (_:i∈Finset.range (s+1)):
   (∑U∈J with g U=i,f U)≤4*W^13*(a*nu n s/(n:ℝ)^k):=by
  let X:=J.filter (fun U=> g U=i)
  have h1 (U) (hu:U∈X):U.card=s∧∃C⊆U,(U\C).card=i∧U\C⊆N C:=by
   obtain ⟨hu,h⟩:=mf.mp hu
   exact ⟨(hj U hu).1,C U,hC U hu,h,hN U hu⟩
  have h₂:=L40a_m153 X s i W hs (le_trans (by norm_num:(2:ℝ)≤10000) hw) hw' N hd h1
  let t:=(W^4)^i*(n:ℝ)^k
  have ht:0< t:=by unfold t; positivity
  have h3 (U) (hu:U∈X):f U*t≤ b*(W^13*(n:ℝ)^i):=by
   obtain ⟨hu,he⟩:=mf.mp hu
   obtain ⟨r,hf,h4,h5⟩:=hr U hu
   change (U\C U).card=i at he
   have h6:=L40a_m151 hn _ k r hk (hK U hu) h4 h5
   subst i
   refine (L40a_m225 hf ht.le).trans ?_
   change b*2^r*t≤_
   refine le_trans ?_ (L40a_m226 h6 hb)
   unfold t W
   exact le_of_eq (by ring)
  apply le_of_mul_le_mul_right _ ht
  rw[sum_mul]
  have h4:=sls h3
  rw[sum_const,nsmul_eq_mul] at h4
  refine h4.trans ?_
  have h5:=L40a_m225 h₂ (by positivity:0≤ b*W^13)
  calc
   _=X.card*(n:ℝ)^i*(b*W^13):=by ring
   _≤_:=h5
   _=4*W^13*(a*nu n s/(n:ℝ)^k)*t:=by unfold nu b t; field_simp
 have h:=sls hi
 rw[sum_fiberwise_of_maps_to hg,sum_const,nsmul_eq_mul] at h
 simp at h
 refine h.trans ?_
 rw[←mul_assoc]
 apply L40a_m225 _ (by unfold nu; positivity)
 change (s:ℝ)≤W at hw'
 have h1:((s:ℝ)+1)*4≤W^2:=by nlinarith only[hw,hw']
 linarith only[L40a_m225 h1 (by positivity:0≤W^13)]
lemma L40a_m160 (m i l:ℕ)
  (hm:i*l≤ m+1102*l+1) (f a:ℝ) (hf:0≤ f) (ha:0≤ a)
  (h:f*2^m≤2*a):
  f*((2:ℝ)^i)^l≤4*a*(powN n (1/1000000))^l:=by
 have hW:(2:ℝ)^1102≤ powN n (1/1000000):=
  (L40a_m228 L40a_m230 (by decide:1102≤500000)).trans (L40a_m150 hn).1
 rw[←pow_mul]
 refine (L40a_m226 (L40a_m228
  L40a_m230 hm) hf).trans ?_
 rw[pow_succ,pow_add,pow_mul]
 have hx:=mul_le_mul h (pow_le_pow_left₀ (by positivity) hW l) (by positivity) (by positivity)
 rw[←mul_assoc f,←mul_assoc f]
 refine (L40a_m225 hx L40a_m229).trans ?_
 exact le_of_eq (by ring)
lemma L40a_m165 (i j k r:ℕ)
  (hr:r≤1+i.choose 2) (hr':r≤1+j.choose 2+k.choose 2)
  (hj:(j:ℝ)≤(3/2)*L n) (hk:(k:ℝ)≤(3/2)*L n) (hi:j+k≤ i+2):
  (i<20→ r≤500000)∧(20≤ i→(r:ℝ)≤(4/5)*L n*i):=by
 have hl:=(L40a_m40 hn).2.1
 have h0 (hi:i≤100):r≤50000:=by
  have hh:=Nat.choose_le_choose 2 hi
  rw[show Nat.choose 100 2=4950 by decide] at hh
  omega
 refine ⟨fun h=>(h0 (by omega)).trans (by decide),?_⟩
 intro h
 by_cases h':i≤100
 ·have h1:(r:ℝ)≤50000:=mod_cast h0 h'
  have h₂:(20:ℝ)≤ i:=mod_cast h
  linarith only[h1,mul_le_mul hl h₂ (by norm_num) (by linarith only[hl])]
 have h1 (j:ℕ) (h:(j:ℝ)≤(3/2)*L n):(j.choose 2:ℝ)≤(3/4)*L n*j:=by
  have he:(j.choose 2:ℝ)*2+j=(j:ℝ)*j:=mod_cast L40a_m161 j
  linarith only[he,Nat.cast_nonneg (α:=ℝ) j,
   L40a_m225 h (Nat.cast_nonneg (α:=ℝ) j)]
 have h₂:(100:ℝ)≤ i:=by exact_mod_cast (show 100≤ i by omega)
 have h3:(j:ℝ)+k≤(i:ℝ)+2:=mod_cast hi
 have h4:(r:ℝ)≤1+(j.choose 2:ℝ)+k.choose 2:=mod_cast hr'
 have hl0:0≤L n:=(L40a_m214 hl).le
 linarith only[h1 j hj,h1 k hk,h4,L40a_m226 h₂ hl0,
  L40a_m226 h3 hl0,hl]
lemma L40a_m194 (M:Fam n)
  (hm:∀a,(M.filter (fun U=> a∈U)).card≤1101)
  (X:Block n→Block n) (hx:∀U∈M,X U⊆U∧(U\X U).card≤1100)
  (hx':∀a,(M.filter (fun U=> a∈X U)).card≤1)
  (Z C:Block n) (hc:∀U∈M,(C∩U).card≤1)
  (hz:∀U∈M,((Z∩U).card:ℝ)≤(3/2)*L n):
  let i:=(Z\C).card
  let r:=(pairs Z∩inside M).card
  (i<20→ r≤500000)∧(20≤ i→(r:ℝ)≤(4/5)*L n*i):=by
 intro i r
 let y:=fun U=>((Z\C)∩U).card
 let z:=fun U=>((Z\C)∩X U).card
 let t:=fun U=>(Z∩U).card
 have h0 (U) (hu:U∈M):z U≤ y U∧y U≤ z U+1100∧t U≤ y U+1:=
  L40a_m192 Z C U (X U) (hc U hu) (hx U hu).1 (hx U hu).2
 have h1:(∑U∈M,y U)≤ i*1101:=L40a_m187 M id 1101 hm (Z\C)
 have h₂:(∑U∈M,z U)≤ i:=by
  simpa only[mul_one] using L40a_m187 M X 1 hx' (Z\C)
 have h3:r≤∑U∈M,(t U).choose 2:=L40a_m189 M Z
 constructor
 ·intro hi
  have h4 (U) (hu:U∈M):(t U).choose 2≤20*y U:=by
   have hy:y U≤ i:=clc inter_subset_left
   refine (Nat.choose_le_choose 2 (h0 U hu).2.2).trans ?_
   have he:(y U+1).choose 2*2=(y U+1)*y U:=by
    simpa using Nat.choose_succ_right_eq (y U+1) 1
   have ht:=Nat.mul_le_mul_right (y U) (show y U+1≤20 by omega)
   omega
  have h5:=sls h4
  rw[←mul_sum] at h5
  omega
 intro _
 have h4 (U) (hu:U∈M):
   ((t U).choose 2:ℝ)≤(3/4)*L n*z U+1101*y U:=by
  obtain ⟨ha,hb,hd⟩:=h0 U hu
  apply L40a_m193 hn _ _ _ ha hb hd
  refine (Nat.cast_le.mpr (clc ?_)).trans (hz U hu)
  intro a h
  obtain ⟨ha,hb⟩:=mi.mp h
  exact mi.mpr ⟨(msd.mp ha).1,(hx U hu).1 hb⟩
 have h5:=sls h4
 rw[sum_add_distrib,←mul_sum,←mul_sum] at h5
 have h6:(r:ℝ)≤∑U∈M,((t U).choose 2:ℝ):=mod_cast h3
 have h7:(∑U∈M,(y U:ℝ))≤ i*1101:=mod_cast h1
 have h8:(∑U∈M,(z U:ℝ))≤ i:=mod_cast h₂
 have hL:100000000≤L n:=by
  have he:log n≤L n:=by
   have ht:=L40a_m243
   have ht':=L40a_m242
   exact (le_div_iff₀ ht').mpr (mul_le_of_le_one_right
    (log_pos (L40a_m40 hn).1).le ht.le)
  linarith only[he,(L40a_m13 hn).2]
 linarith only[h5,h6,h7,L40a_m226 h8 (by linarith only[hL]:0≤L n),
  L40a_m225 hL (Nat.cast_nonneg (α:=ℝ) i),Nat.cast_nonneg (α:=ℝ) i]
lemma L40a_m197
  (s:ℕ) (hs:4≤ s) (F J:Fam n) (hf:F⊆pairs univ)
  (hn1:100≤(n:ℝ)) (ht:(s:ℝ)≤ powN n (1/1000000))
  (hf':(F.card:ℝ)≤ n*powN n (1/1000000))
  (hd:∀a,((F.filter (fun e=> a∈e)).card:ℝ)≤(powN n (1/1000000))^2)
  (a:ℝ) (ha:0≤ a) (f:Block n→ℝ)
  (hj:∀U∈J,U.card=s∧2≤(pairs U∩F).card∧(pairs U∩F).card≤500000∧
   f U≤4*a*(2:ℝ)^(-d s)*2^(pairs U∩F).card):
  let W:=powN n (1/1000000)
  (∑U∈J,f U)≤4*W^13*(a*nu n s/(n:ℝ)^2):=by
 intro W
 let X:=(univ:Block n).powersetCard s
 let r:=fun U=>((pairs U∩F).card:ℝ)
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw0:=L40a_m214 hw
 have hn0:=L40a_m211 hn1
 have hm:(n:ℝ)≤2*((univ:Block n).card:ℝ):=by
  rw[card_univ,Fintype.card_fin]
  linarith only[hn1]
 have h1:=L40a_m82 univ F s hn1 hm W (L40a_m235 (L40a_m236 hw)) hs ht
  hf (by exact hf') hd 1 zero_le_one (by rw[mul_one]; exact hf')
 rw[mul_one,card_univ,Fintype.card_fin] at h1
 have h₂:J⊆X:=fun U hu=> mc.mpr ⟨subset_univ _,(hj U hu).1⟩
 have h3:(J.card:ℝ)≤(n.choose s:ℝ)*W^12/(n:ℝ)^2:=by
  have h4:(J.card:ℝ)≤∑U∈J,r U*(r U-1):=by
   have hh (U) (hu:U∈J):1≤ r U*(r U-1):=by
    have hr:2≤ r U:=by unfold r; exact_mod_cast (hj U hu).2.1
    nlinarith only[hr]
   simpa using sls hh
  refine (h4.trans (sum_le_sum_of_subset_of_nonneg h₂ ?_)).trans h1
  intro U _ _
  by_cases h:(pairs U∩F).card=0
  ·simp[r,h]
  have hr:1≤ r U:=by
   unfold r
   exact_mod_cast (show 1≤(pairs U∩F).card by omega)
  nlinarith only[hr]
 have h4 (U) (hu:U∈J):f U≤4*a*(2:ℝ)^(-d s)*W:=by
  obtain ⟨_,_,hr,h⟩:=hj U hu
  exact h.trans (L40a_m226
   ((L40a_m228 L40a_m230 hr).trans (L40a_m150 hn).1) (by positivity))
 have h5:=sls h4
 rw[sum_const,nsmul_eq_mul] at h5
 refine h5.trans ((L40a_m225 h3 (by positivity)).trans ?_)
 exact le_of_eq (by unfold nu; ring)
end
lemma L40a_m200 (M:Fam n) (Z D:Block n) (hd:D∈M)
  (hm:∀a,(M.filter (fun U=> a∈U)).card≤1101)
  (hm':∀U∈M,∀V∈M,U≠V→(U∩V).card≤1)
  (hn:cutoff≤ n) (w a:ℝ) (hw:0≤ w) (ha:0≤ a)
  (h:w*2^(pairs Z\inside M).card≤2*a):
  w*((2:ℝ)^(Z∩D).card)^(Z\D).card≤4*a*(powN n (1/1000000))^(Z\D).card:=
 L40a_m160 hn _ _ _ (L40a_m196 M Z D hd hm hm') _ _ hw ha h
section
variable (hn:cutoff≤ n) (hs:Sparse n A x)
include hn hs
lemma L40a_m46
  (u:ThinSetup n A k H j r)
  (i:Item n) (hi:i∈(sparseTrial A k H j r).C)
  (Q:Fam n) (hq:Q=∅∨∃v∈(sparseTrial A k H j r).C,v.2=Q)
  (h c:ℝ) (hh:|h|≤(L n)^10/n):
  let f:=((inside (H∪(i.2∪Q))).card:ℝ)
  |(c+h*(f-d n/2)+(d n-f)*log ((exp h+1)/2)) -
   (h*f/2+d n*h^2/8+c)|≤ eps n/800:=by
 intro f
 let T:=H∪(i.2∪Q)
 have hr:=u.ht.1
 obtain ⟨_,hA,hμ⟩:=L40a_m41 hn hs
 obtain ⟨hp1,hp2,_⟩:=L40a_m45 u i.2 (Or.inr ⟨i,hi,rfl⟩)
 obtain ⟨hq1,hq2,_⟩:=L40a_m45 u Q hq
 have ht:∀U∈T,U.card≤A:=by
  intro U hU
  rcases mu.mp hU with hU | hU
  ·exact (hr.2.1 U hU).1.le
  rcases mu.mp hU with hU | hU
  ·exact (hp2 U hU).trans (Nat.sub_le A 1)
  ·exact (hq2 U hU).trans (Nat.sub_le A 1)
 have hT:(T.card:ℝ)≤4*n:=by
  have hk:T.card≤H.card+(n+n):=by
   have hv:(@Finset.card (Block n) (i.2∪Q))≤ n+n:=by
    have hx:(i.2∪Q).card≤ i.2.card+Q.card:=card_union_le _ _
    omega
   have hx:T.card≤H.card+(i.2∪Q).card:=card_union_le _ _
   omega
  have hw:(T.card:ℝ)≤H.card+((n:ℝ)+n):=mod_cast hk
  linarith only[hw,hr.1,hμ]
 have hf:f≤ d n:=by
  have hb:=clc (L40a_m22 T)
  rw[pairs,cpc,card_univ,Fintype.card_fin] at hb
  exact Nat.cast_le.mpr hb
 refine L40a_m43 hn f h c (by unfold f; positivity) hf ?_ hh
 exact (L40a_m44 T A ht).trans
  (mul_le_mul hT (pow_le_pow_left₀ (by positivity) hA 2) (sq_nonneg _) (by positivity))
lemma L40a_m52:
  let B:=A-1
  (n:ℝ)^2/(L n)^2/256≤ pwr B∧pwr B≤(n:ℝ)^2/(L n)^2*4:=by
 intro B
 obtain ⟨hn1,hL,_⟩:=L40a_m40 hn
 have hp:=zero_lt_one.trans hn1
 have hl:=L40a_m214 hL
 have ha:=(L40a_m41 hn hs).1
 have hB:(B:ℝ)=(A:ℝ)-1:=by
  unfold B
  rw[Nat.cast_sub (L40a_m252 ha),Nat.cast_one]
 let y:=log (L n)/log 2
 have hp2:=L40a_m231
 have h₂:=L40a_m230
 have hL2:(2:ℝ)^(L n)=n:=rpow_logb hp2 one_lt_two.ne' hp
 have hy:(2:ℝ)^y=L n:=rpow_logb hp2 one_lt_two.ne' hl
 have h0:(2:ℝ)^(L n*2 - y*2)=(n:ℝ)^2/(L n)^2:=by
  rw[rpow_sub hp2,rpow_mul hp2.le,rpow_mul hp2.le y,
   hL2,hy,rpow_two,rpow_two]
 have hg:=abs_le.mp hs.1
 unfold g at hg
 have eh:2*log (L n)/log 2=2*y:=by unfold y; ring
 have h1:=rpow_le_rpow_of_exponent_le h₂
  (show L n*2 - y*2 - 8≤(B:ℝ) by linarith only[hg,hB,eh])
 have h3:=rpow_le_rpow_of_exponent_le h₂
  (show (B:ℝ)≤L n*2 - y*2+2 by linarith only[hg,hB,eh])
 rw[rpow_sub hp2,h0,rpow_natCast] at h1
 rw[rpow_add hp2,h0,rpow_natCast] at h3
 unfold pwr
 constructor
 ·norm_num at h1
  exact h1
 ·norm_num at h3
  exact h3
lemma L40a_m53:
  4≤ n∧6*L n≤ n∧A≤ n∧(A:ℝ)≤(n:ℝ)/2∧
  (A:ℝ)^2≤ powN n (1/1000000)∧
  (n:ℝ)^2/4≤ d n:=by
 obtain ⟨hn1,hL,_⟩:=L40a_m40 hn
 have hp:=zero_lt_one.trans hn1
 have h1:=L40a_m215 hL
 have ha:=(L40a_m41 hn hs).2.1
 obtain ⟨_,hT,ht,_⟩:=L40a_m42 hn
 have hq:=L40a_m228 h1 (show 3≤10 by decide)
 have hl:6*L n≤(n:ℝ):=by
  have h₂:=L40a_m225 h1 (L40a_m214 hL).le
  have h3:=L40a_m225 hL (sq_nonneg (L n))
  linarith only[h₂,h3,hL,hq,hT,ht]
 have hn4:4≤ n:=by exact_mod_cast (show (4:ℝ)≤ n by linarith only[hl,hL])
 refine ⟨hn4,hl,?_,by linarith only[ha,hl],?_,?_⟩
 ·exact_mod_cast (show (A:ℝ)≤ n by linarith only[ha,hl,hL])
 ·have h₂:=pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2
  linarith only[h₂,hq,hT,L40a_m225 hL (sq_nonneg (L n)),sq_nonneg (L n)]
 obtain ⟨k,rfl⟩:∃k,n=k+1:=⟨n-1,by omega⟩
 have h₂:(4:ℝ)≤(k:ℝ)+1:=mod_cast hn4
 have h3:(k+1).choose 2*2=k*(k+1):=by
  have hm:=Nat.choose_succ_right_eq (k+1) 1
  simpa [mul_comm] using hm
 have h4:d (k+1)*2=(k:ℝ)*(k+1):=by unfold d; exact_mod_cast h3
 rw[Nat.cast_add,Nat.cast_one]
 nlinarith only[h₂,h4]
lemma L40a_m54
  (M:ℕ) (hM:M≤ n) (q:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x)):
  let T:=powN n (1/1000000)
  let B:=A-1
  let μ:=nu n A
  0≤μ∧0≤ nu M B∧nu M B≤μ*T*n∧q*μ≤T∧q*nu M B≤T^2*n:=by
 intro T B μ
 obtain ⟨hn1,hL,_⟩:=L40a_m40 hn
 obtain ⟨hA,ha,_⟩:=L40a_m41 hn hs
 obtain ⟨_,_,han,hna,_⟩:=L40a_m53 hn hs
 obtain ⟨ht,hT,_⟩:=L40a_m42 hn
 have ht1:10000≤T:=ht
 have ht0:=L40a_m214 ht1
 have hp:=zero_lt_one.trans hn1
 have hl:=L40a_m214 hL
 have hm:0≤μ:=by unfold μ nu; positivity
 have hm':0≤ nu M B:=by unfold nu; positivity
 have hB:(B:ℝ)+1=(A:ℝ):=mod_cast (L40a_m216 hA).symm
 have hb:nu n B*((n:ℝ)-B)=μ*A*pwr B:=by
  have hh:=L40a_m51 n B ((Nat.sub_le A 1).trans han)
  rw[hB,(L40a_m216 hA).symm] at hh
  exact hh
 have hmn:nu M B≤ nu n B:=
  L40a_m225 (Nat.cast_le.mpr (Nat.choose_le_choose B hM)) (by positivity)
 have hv:nu M B≤μ*T*n:=by
  have hP:pwr B≤(n:ℝ)^2/(L n)^2*4:=(L40a_m52 hn hs).2
  have ha':(A:ℝ)*pwr B≤T*(n:ℝ)*((n:ℝ)/2):=by
   have hT':24≤T*L n:=by
    linarith only[mul_le_mul ht1 hL (by norm_num) ht0.le]
   refine (mul_le_mul ha hP (by unfold pwr; positivity) (by positivity)).trans ?_
   field_simp
   linarith only[hT',L40a_m225 hT' (sq_nonneg (n:ℝ))]
  apply le_trans hmn
  apply le_of_mul_le_mul_right _ (show 0<(n:ℝ)-B by linarith only[hp,hB,hna])
  rw[hb]
  have h1:=L40a_m226 ha' hm
  have h₂:=L40a_m226
   (show (n:ℝ)/2≤(n:ℝ)-B by linarith only[hna,hB])
   (show 0≤μ*T*n by positivity)
  linarith only[h1,h₂]
 have hqμ:q*μ≤T:=by
  refine (L40a_m225 hq' hm).trans ?_
  unfold μ
  rw[hs.2.1]
  unfold powN
  rw[mul_assoc,←rpow_add hp,show -x+x=0 by ring,rpow_zero,mul_one]
  exact hT
 refine ⟨hm,hm',hv,hqμ,?_⟩
 linarith only[L40a_m226 hv hq,
  L40a_m225 hqμ (show 0≤T*n by positivity)]
lemma L40a_m59:
  2/pwr (A-1)≤ powN n (1/1000000)/(n:ℝ)^2:=by
 obtain ⟨hn1,hL,_⟩:=L40a_m40 hn
 have h1:=L40a_m215 hL
 have hl:=L40a_m214 hL
 have hp:=zero_lt_one.trans hn1
 have ht:512*(L n)^2≤ powN n (1/1000000):=by
  have h₂:=L40a_m225 (show 512≤L n by linarith only[hL])
   (sq_nonneg (L n))
  have h3:=L40a_m228 h1 (by decide:3≤10)
  linarith only[h₂,h3,(L40a_m42 hn).2.1]
 refine (div_le_div_of_nonneg_left L40a_m229
  (by positivity) (L40a_m52 hn hs).1).trans ?_
 field_simp
 linarith only[ht]
lemma L40a_m60
  (h:ℝ) (hh:|h|≤(L n)^10/n):
  |h|≤1/4∧((A-1:ℕ):ℝ)*|h|≤1/2∧d A*|h|≤1/2:=by
 obtain ⟨hn1,hL,_,_,_,he⟩:=L40a_m40 hn
 let T:=powN n (1/1000000)
 have hv:=L40a_m55 hn (by decide:2≤999)
 have ht:10000≤T:=(L40a_m42 hn).1
 have ht1:=L40a_m215 ht
 have hp:=zero_lt_one.trans hn1
 have hx:T^2/(n:ℝ)≤1/4:=by
  have h0:100*T^2/(n:ℝ)≤ eps n/800:=hv
  rw[mul_div_assoc] at h0
  linarith only[he,h0]
 have hh':|h|≤T/n:=
  hh.trans (L40a_m227 (L40a_m42 hn).2.1 hp.le)
 have ha:(A:ℝ)^2≤T:=(L40a_m53 hn hs).2.2.2.2.1
 have hprod (u:ℝ) (hu:u≤T):u*|h|≤1/4:=by
  have ht0:0≤T:=(L40a_m214 ht).le
  have h0:=mul_le_mul hu hh' (abs_nonneg h) ht0
  rw[←mul_div_assoc,←sq] at h0
  exact h0.trans hx
 have hh1:|h|≤1/4:=by simpa using hprod 1 ht1
 have h1:((A-1:ℕ):ℝ)≤T:=by
  refine (Nat.cast_le.mpr (Nat.sub_le A 1)).trans ?_
  exact L40a_m241 (L40a_m41 hn hs).1 ha
 have h₂:d A≤T:=by
  apply le_trans _ ha
  unfold d
  exact_mod_cast Nat.choose_le_pow A 2
 exact ⟨hh1,(hprod _ h1).trans (by norm_num),(hprod _ h₂).trans (by norm_num)⟩
lemma L40a_m62 (P Q:Fam n)
  (hp:P.card≤ n) (hq:Q.card≤ n) (p:Block n→Prop) (q:Block n→Prop):
  (num P p+num Q q)*n/pwr (A-1)≤ powN n (1/1000000):=by
 have hp':num P p≤ n:=
  Nat.cast_le.mpr ((card_filter_le P p).trans hp)
 have hq':num Q q≤ n:=
  Nat.cast_le.mpr ((card_filter_le Q q).trans hq)
 have hn1:=(L40a_m40 hn).1
 have hn0:=zero_lt_one.trans hn1
 have ht:=L40a_m59 hn hs
 calc
  _≤(2*(n:ℝ))*n/pwr (A-1):=by
   apply L40a_m227 _ (by unfold pwr; positivity)
   exact L40a_m225 (by linarith only[hp',hq']) hn0.le
  _=2/pwr (A-1)*(n:ℝ)^2:=by ring
  _≤_:=(le_div_iff₀ (by positivity)).mp ht
lemma L40a_m63
  (H P Q:Fam n) (hp:P.card≤ n) (hq:Q.card≤ n)
  (q h:ℝ) (hq0:0≤ q) (hq':q≤(L n)^10*powN n (-x))
  (hh:|h|≤(L n)^10/n):
  let B:=A-1
  let R:=leftV H
  let V:=nu R.card B
  let F:=inside (H∪(P∪Q))
  let f:=(F.card:ℝ)
  let lpart:=L40a_m220 B P Q
  let rpart:=L40a_m233 B P Q
  let b:=(num P (fun U=>U.card=B∧∀W∈Q,4*(U∩W).card≤3*B)+
   num Q (fun W=>W.card=B∧∀U∈P,4*(U∩W).card≤3*B))*n/pwr B
  let T:=L40a_m222 A B H (P∪Q) R
  let E0:=L40a_m219 B F
  let K:=L40a_m221 A T F (lpart∪rpart) E0
  let p:=L40a_m218 n B q h
  let S0:=nu n A+q*V - q^2*V/2+q*V*d B*(h/2+f/d n)+b
  ∀(m:ℕ) (z:Fin m→Block n),univ.image z=K→
   let E:=fun i=>E0 (z i)
   |(∑i,allOn p (E i))-S0|≤ eps n/800→
   (∑i,(allOn p (E i))^2)≤ eps n/800:=by
 intro B R V F f lpart rpart b T E0 K p S0 m z him E hS
 let W:=powN n (1/1000000)
 obtain ⟨hn1,hL,hd,_,_,he⟩:=L40a_m40 hn
 obtain ⟨hA,hA',hμ⟩:=L40a_m41 hn hs
 have ht:10000≤W:=(L40a_m42 hn).1
 have ht1:=L40a_m215 ht
 have ht0:=L40a_m214 ht
 have hn0:=zero_lt_one.trans hn1
 have hAB:A=B+1:=L40a_m216 hA
 have hB:=L40a_m238 hA
 obtain ⟨hh0,hh1,_⟩:=L40a_m60 hn hs h hh
 have hz (i:Fin m):z i∈K:=by
  rw[←him]
  exact mem_image.mpr ⟨i,mem_univ i,rfl⟩
 have hm (i:Fin m) (_:i∈univ):allOn p (E i)≤W/(n:ℝ)^2:=by
  obtain ⟨hU,_,hk⟩:=mf.mp (hz i)
  have hu:B≤(z i).card:=by
   rcases mu.mp hU with a | a
   ·have hu:(z i).card=A:=
     (mc.mp (msd.mp a).1).2
    omega
   ·exact (mc.mp (msd.mp a).1).2.ge
  have hx:B≤(pairs (z i)\F).card:=by
   apply L40a_m57 F (z i) B hB hu
   rcases hk with hk | ⟨ha,Y,hy,_,he⟩
   ·exact Or.inl hk
   refine Or.inr ⟨ha.trans hAB,Y,?_,he⟩
   rcases mu.mp hy with hy | hy<;> exact (mf.mp hy).2.1
  exact (L40a_m58 B hB F (z i) q h hh0 hh1 hx).trans (L40a_m59 hn hs)
 have hf:f≤ d n:=by
  have hh':=clc (L40a_m22 (H∪(P∪Q)))
  rw[pairs,cpc,card_univ,Fintype.card_fin] at hh'
  exact Nat.cast_le.mpr hh'
 have hr:R.card≤ n:=by
  have h0:=clc (subset_univ R)
  simpa using h0
 obtain ⟨_,hV,_,_,hv⟩:=L40a_m54 hn hs R.card hr q hq0 hq'
 have hd':d B≤W:=by
  apply le_trans _ (L40a_m53 hn hs).2.2.2.2.1
  unfold d
  exact_mod_cast (Nat.choose_le_pow B 2).trans
   (Nat.pow_le_pow_left (Nat.sub_le A 1) 2)
 have hb:b≤W:=L40a_m62 hn hs P Q hp hq _ _
 have hb':=L40a_m61 n (nu n A) q V f (d n) (d B) h b (∑i,allOn p (E i))
  (eps n/800) W hn1.le ht1 hμ hv hq0 hV hf hd (by unfold d; positivity) hd'
  (by linarith only[hh0,le_abs_self h]) hb (by linarith only[he]) hS
 refine (L40a_m56 univ p (L40a_m31 q h hq0 B) E
  (W/(n:ℝ)^2) _ (by positivity) hm hb').trans ?_
 refine le_trans ?_ (L40a_m55 hn (by decide:4≤999))
 change W/(n:ℝ)^2*(6*W^3*n)≤100*W^4/n
 field_simp
 norm_num
lemma L40a_m69
  (q h:ℝ) (hq:0≤ q) (hh:|h|≤(L n)^10/n)
  (U:Block n) (F:Fam n) (hu:U.card≤A)
  (hF:(pairs U∩F).card≤1):
  let B:=A-1
  let E:=(pairs U\F)∪(if U.card=B then {U} else ∅)
  let p:=L40a_m218 n B q h
  allOn p E≤4*(if U.card=B then q else 1)*(2:ℝ)^(-d U.card):=by
 intro B E p
 let x:=exp h/(exp h+1)
 let M:=pairs U\F
 have hp:0< x:=by unfold x; positivity
 have hA:=(L40a_m41 hn hs).1
 obtain ⟨hh0,_,hh2⟩:=L40a_m60 hn hs h hh
 have ht (k:ℕ) (hk:k≤U.card.choose 2):(2*x)^k≤2:=by
  have hka:(k:ℝ)≤ d A:=Nat.cast_le.mpr (hk.trans (Nat.choose_le_choose 2 hu))
  have ht:=(L40a_m225 hka (abs_nonneg h)).trans hh2
  exact (L40a_m39 h hh0 k ht).2.1
 have hv:allOn p E=(if U.card=B then 1-exp (-q) else 1)*x^M.card:=
  L40a_m108 U F B (L40a_m238 hA) x (1-exp (-q))
 rw[hv,mul_comm]
 have h₂:(if U.card=B then 1-exp (-q) else 1)≤ if U.card=B then q else 1:=by
  split
  ·linarith only[add_one_le_exp (-q)]
  exact le_rfl
 have hp':0≤(if U.card=B then 1-exp (-q) else 1):=by
  split
  ·exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hq))
  exact zero_le_one
 refine (mul_le_mul (L40a_m68 U _ rfl F hF x hp.le ht) h₂ hp' (by positivity)).trans ?_
 exact le_of_eq (by ring)
lemma L40a_m246 (q:ℝ)
  (hq0:0≤ q) (hq':q≤(L n)^10*powN n (-x)):
  let B:=A-1
  let W:=powN n (1/1000000)
  d A≤W∧∀M≤ n,
   5*(W/(n:ℝ)^2)+4*1*nu n A*d A/d n+4*q*nu M B*d B/d n≤40*W^3/n∧
   q*A*nu n A+(q*nu M B*d B)^2/(2*d n)≤3*W^6:=by
 intro B W
 have hn1:=(L40a_m40 hn).1
 obtain ⟨hA,_,hμ⟩:=L40a_m41 hn hs
 obtain ⟨_,_,_,_,hAsq,hN⟩:=L40a_m53 hn hs
 have ht1:=L40a_m215 (L40a_m42 hn).1
 have hqA:(A:ℝ)≤W:=L40a_m241 hA hAsq
 have hdA:d A≤W:=by
  apply le_trans _ hAsq
  unfold d
  exact_mod_cast Nat.choose_le_pow A 2
 have hdB:d B≤W:=by
  refine le_trans ?_ hdA
  exact Nat.cast_le.mpr (Nat.choose_le_choose 2 (Nat.sub_le A 1))
 refine ⟨hdA,?_⟩
 intro M hm'
 obtain ⟨hμ0,hV,_,hμq,hqv⟩:=L40a_m54 hn hs M hm' q hq0 hq'
 exact L40a_m72 (d n) n A (nu n A) (nu M B) q (d A) (d B) W hn1.le ht1 hN
  (by positivity) hqA hμ0 hμ hq0 hV hqv hμq (by unfold d; positivity) hdA
  (by unfold d; positivity) hdB
lemma L40a_m74
  (H P Q:Fam n) (hp:disj P) (hq:disj Q)
  (q h:ℝ) (hq0:0≤ q) (hq':q≤(L n)^10*powN n (-x))
  (hh:|h|≤(L n)^10/n):
  let B:=A-1
  let R:=leftV H
  let V:=nu R.card B
  let F:=inside (H∪(P∪Q))
  let lpart:=L40a_m220 B P Q
  let rpart:=L40a_m233 B P Q
  let T:=L40a_m222 A B H (P∪Q) R
  let E0:=L40a_m219 B F
  let K:=L40a_m221 A T F (lpart∪rpart) E0
  let p:=L40a_m218 n B q h
  let D0:=q*A*nu n A+(q*V*d B)^2/(2*d n)
  ∀(m:ℕ) (z:Fin m→Block n),Function.Injective z→ univ.image z=K→
   let E:=fun i=>E0 (z i)
   ∀D:ℝ,D-D0≤ eps n/800→
   ∃t:ℝ,0≤ t∧t≤1/4∧t*D≤ eps n/800∧
    ∀i,(∑j∈univ with ¬Disjoint (E i) (E j),allOn p (E j))≤ t:=by
 intro B R V F lpart rpart T E0 K p D0 m z hz him E D hD
 let W:=powN n (1/1000000)
 have hn1:=(L40a_m40 hn).1
 have hd:=(L40a_m40 hn).2.2.1
 have hA:=(L40a_m41 hn hs).1
 have ht:10000≤W:=(L40a_m42 hn).1
 have ht1:=L40a_m215 ht
 have ht0:=L40a_m214 ht
 have hn0:=zero_lt_one.trans hn1
 have hAB:A=B+1:=L40a_m216 hA
 have hB:=L40a_m238 hA
 obtain ⟨hh0,hh1,_⟩:=L40a_m60 hn hs h hh
 have hU (U:Block n) (hu:U∈K):U.card=A∨U.card=B:=L40a_m224 (mf.mp hu).1
 have hK (U) (hu:U∈K):=L40a_m245 U hu
 let w:=fun U=> allOn p (E0 U)
 have hm (U:Block n) (hu:U∈K):w U≤W/(n:ℝ)^2:=by
  have h':=hU U hu
  have hx:B≤(pairs U\F).card:=by
   apply L40a_m57 F U B hB (L40a_m247 h').1
   rcases hK U hu with h | ⟨ha,Y,_,hb,_,he⟩
   ·exact Or.inl h
   exact Or.inr ⟨ha.trans hAB,Y,hb,he⟩
  exact (L40a_m58 B hB F U q h hh0 hh1 hx).trans (L40a_m59 hn hs)
 obtain ⟨hdA,haux⟩:=L40a_m246 hn hs q hq0 hq'
 have hR:R.card≤ n:=by simpa using clc (subset_univ R)
 obtain ⟨ht2,ht3,ht4⟩:=L40a_m73 hn D D0 hD (haux R.card hR).2
 refine ⟨(W+1)*(40*W^3/n),ht2,ht3,ht4,?_⟩
 have hw (U:Block n) (hu:U∈K) (hf:(pairs U∩F).card≤1):
   w U≤4*(if U.card=B then q else 1)*(2:ℝ)^(-d U.card):=
  L40a_m69 hn hs q h hq0 hh U F (L40a_m247 (hU U hu)).2 hf
 have hx (e:Block n):(∑i∈univ with e∈E i,allOn p (E i))≤40*W^3/n:=by
  have hy:=(L40a_m70 A B hAB hB K P Q F hp hq E0 (fun _=> rfl) hU hK w
   (W/(n:ℝ)^2) q (by positivity) hq0 hm hw hd e).trans (haux n le_rfl).1
  rw[sum_filter,←him,sum_image hz.injOn] at hy
  rw[sum_filter]
  exact hy
 intro i
 have hnw (j:Fin m) (_:j∈univ):0≤ allOn p (E j):=
  prod_nonneg fun e _=>(L40a_m31 q h hq0 B e).1
 refine (L40a_m71 univ E _ hnw _ hx (E i)).trans ?_
 apply L40a_m225 _ (by positivity)
 have hzi:z i∈K:=by rw[←him]; exact mem_image.mpr ⟨i,mem_univ i,rfl⟩
 have hi:(z i).card≤A:=(L40a_m247 (hU _ hzi)).2
 have hc:(E i).card≤A.choose 2+1:=by
  refine (card_union_le _ _).trans ?_
  have h1:=clc (sdiff_subset (s:=pairs (z i)) (t:=F))
  rw[pairs,cpc] at h1
  have h₂:=Nat.choose_le_choose 2 hi
  split<;> simp[pairs]<;> omega
 have hc':((E i).card:ℝ)≤ d A+1:=by unfold d; exact_mod_cast hc
 linarith only[hc',hdA]
lemma L40a_m75 (avd:NoHits)
  (u:ThinSetup n A k H j r)
  (counts:∀q h:ℝ,0≤ q→ q≤(L n)^10*powN n (-x)→|h|≤(L n)^10/n→
  let C:=(sparseTrial A k H j r).C
  ∀i∈C,∀Q:Fam n,(Q=∅∨∃v∈C,v.2=Q)→
  let P:=i.2
  let B:=A-1
  let R:=leftV H
  let V:=nu R.card B
  let F:=inside (H∪(P∪Q))
  let f:=(F.card:ℝ)
  let lpart:=L40a_m220 B P Q
  let rpart:=L40a_m233 B P Q
  let b:=(num P (fun U=>U.card=B∧∀W∈Q,4*(U∩W).card≤3*B)+
   num Q (fun W=>W.card=B∧∀U∈P,4*(U∩W).card≤3*B))*n/pwr B
  let T:=L40a_m222 A B H (P∪Q) R
  let E0:=L40a_m219 B F
  let K:=L40a_m221 A T F (lpart∪rpart) E0
  let p:=L40a_m218 n B q h
  let S0:=nu n A+q*V - q^2*V/2+q*V*d B*(h/2+f/d n)+b
  let D0:=q*A*nu n A+(q*V*d B)^2/(2*d n)
  let δ:=eps n/800
  (Q=∅→(∑U∈T\K,allOn p (E0 U))≤δ)∧
  ∀(m:ℕ) (z:Fin m→Block n),Function.Injective z→ univ.image z=K→
   let E:=fun i=>E0 (z i)
   let J:=(univ:Finset (Fin m×Fin m)).filter
    fun ij=> ij.1< ij.2∧¬Disjoint (E ij.1) (E ij.2)
   let cov:=fun ij:Fin m×Fin m=>
    allOn p (E ij.1∪E ij.2) - allOn p (E ij.1)*allOn p (E ij.2)
   |(∑i,allOn p (E i))-S0|≤δ∧
   (∑ij∈J,cov ij)-D0≤δ∧
   ∃D⊆J,
    let corr:=∑ij∈D,
     let U:=E ij.1∪E ij.2
     allOn p U*(∑k∈univ with k≠ij.1∧k≠ij.2∧¬Disjoint (E k) U,
      allOn p (E k\U))
    (-δ)≤(∑ij∈D,cov ij)-D0∧corr≤δ):
  PlantedPhi A x H k j r:=by
 intro q h hq hq' hh C i hi Q hQ P B R V xi cnt safe f a v
 obtain ⟨hA,_,_⟩:=L40a_m41 hn hs
 obtain ⟨_,_,hN,_,he,he'⟩:=L40a_m40 hn
 have hg:∀U∈H,U.card=A:=fun U hU=>(u.ht.1.2.1 U hU).1
 let F:=inside (H∪(P∪Q))
 let lpart:=L40a_m220 B P Q
 let rpart:=L40a_m233 B P Q
 let b:=(num P (fun U=>U.card=B∧∀W∈Q,4*(U∩W).card≤3*B)+
  num Q (fun W=>W.card=B∧∀U∈P,4*(U∩W).card≤3*B))*n/pwr B
 let T:=L40a_m222 A B H (P∪Q) R
 let E0:=L40a_m219 B F
 let K:=L40a_m221 A T F (lpart∪rpart) E0
 obtain ⟨m,z,hz,him⟩:=L40a_m48 K
 have hc:=counts q h hq hq' hh i hi Q hQ
 obtain ⟨ho,hmain⟩:=hc
 obtain ⟨hS,hcov,D,hd,hd0,hd1⟩:=hmain m z hz him
 obtain ⟨hp,_,hpd,_⟩:=L40a_m45 u i.2 (Or.inr ⟨i,hi,rfl⟩)
 obtain ⟨hqcard,_,hqd,_⟩:=L40a_m45 u Q hQ
 have hsq:=L40a_m63 hn hs H P Q hp hqcard q h hq hq' hh m z him hS
 obtain ⟨t,ht,ht',htc,htm⟩:=
  L40a_m74 hn hs H P Q hpd hqd q h hq hq' hh m z hz him _ hcov
 have hiK (i:Fin m):z i∈K:=by
  rw[←him]
  exact mem_image.mpr ⟨i,mem_univ i,rfl⟩
 have hsub:univ.image z⊆T:=by
  rw[him]
  exact fsb _ _
 have hE (i:Fin m):(E0 (z i)).Nonempty:=(mf.mp (hiK i)).2.1
 have hl:=L40a_m46 hn hs u i hi Q hQ h (-q*cnt) hh
 have hb:safe*n/pwr B≤ b:=L40a_m227
  (L40a_m225 (L40a_m47 P Q B).1 (by positivity)) (by unfold pwr; positivity)
 have hb' (h:Q=∅):b=safe*n/pwr B:=by
  unfold b
  rw[(L40a_m47 P Q B).2 h]
 refine L40a_m32 avd P Q H A (le_trans (by decide) hA) hg hN q h hq z hz t (eps n/800) b ht ht'
  (by linarith only[he]) (by linarith only[he']) (by linarith only[he])
  hsub hb hb' ?_ ?_ hE htm hS hsq hcov htc D hd hd0 hd1
 ·have heq:h*f/2+d n*h^2/8+-q*cnt=h*f/2+d n*h^2/8 - q*cnt:=by ring
  rw[←heq]
  exact hl
 ·rw[him]
  exact ho
lemma L40a_m86 (q:ℝ)
  (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x)):
  let W:=powN n (1/1000000)
  let u:=powN n (-1/250)
  0< u∧1≤ u*n∧nu n A≤ u*n∧q≤W*u∧
  q^2*n≤W^2*u∧W^999*u≤ eps n/800∧W*u≤1:=by
 intro W u
 obtain ⟨hn1,_,_,_,_,he⟩:=L40a_m40 hn
 have hp:=zero_lt_one.trans hn1
 have hu:0< u:=by unfold u powN; positivity
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw':=L40a_m215 hw
 have hw0:=L40a_m214 hw
 have hq1:q≤W*powN n (-x):=
  hq'.trans (L40a_m225 (L40a_m42 hn).2.1 (by unfold powN; positivity))
 have hu':u*n=powN n (-1/250+1):=by
  unfold u powN
  rw[rpow_add hp,rpow_one]
 have hu0:1≤ u*n:=by
  rw[hu']
  have hh:=rpow_le_rpow_of_exponent_le hn1.le
   (by norm_num:(0:ℝ)≤-1/250+1)
  rwa [rpow_zero] at hh
 have hμ:nu n A≤ u*n:=by
  rw[hs.2.1,hu']
  exact rpow_le_rpow_of_exponent_le hn1.le (by linarith only[hs.2.2.2])
 have hq2:q≤W*u:=
  hq1.trans (L40a_m226 (rpow_le_rpow_of_exponent_le hn1.le
   (show -x≤-1/250 by linarith only[hs.2.2.1])) hw0.le)
 have hq3:q^2*n≤W^2*u:=by
  refine (L40a_m225 (pow_le_pow_left₀ hq hq1 2) hp.le).trans ?_
  rw[mul_pow,mul_assoc]
  apply L40a_m226 _ (sq_nonneg _)
  unfold powN
  rw[←rpow_mul_natCast hp.le]
  have hh:=rpow_le_rpow_of_exponent_le hn1.le
   (show -x*↑(2:ℕ)+1≤-1/250 by norm_num; linarith only[hs.2.2.1])
  rw[rpow_add hp,rpow_one] at hh
  exact hh
 have h9:8*W^999*u≤W^1000*u:=by
  exact L40a_m225 (L40a_m250 hw (by norm_num) le_rfl) hu.le
 have hb:W^999*u≤ eps n/800:=by
  have hh:W^1000*u≤ eps n/100:=(L40a_m15 hn).2
  linarith only[h9,hh]
 refine ⟨hu,hu0,hμ,hq2,hq3,hb,?_⟩
 have h1:W≤W^999:=by simpa using L40a_m228 hw' (show 1≤999 by decide)
 linarith only[he,hb,L40a_m225 h1 hu.le]
lemma L40a_m96
  (H P Q:Fam n) (hH:regular n A H)
  (hp:P.card≤ n) (hq:Q.card≤ n) (hp1:disj P) (hq1:disj Q)
  (hp2:∀U∈P,U.card≤A-1) (hq2:∀U∈Q,U.card≤A-1):
  let W:=powN n (1/1000000)
  let F:=inside (H∪(P∪Q))
  let m:=(leftV H).card
  100≤(n:ℝ)∧1000≤W∧(A:ℝ)≤W∧(A:ℝ)^2≤W∧
  (n:ℝ)≤2*m∧(n:ℝ)-m≤2*nu n A*W∧(F.card:ℝ)≤ n*W∧
  ∀a,((F.filter (fun e=> a∈e)).card:ℝ)≤W^2:=by
 intro W F m
 obtain ⟨hn1,hL,_,_,_,he⟩:=L40a_m40 hn
 obtain ⟨hA,hA',hμ⟩:=L40a_m41 hn hs
 obtain ⟨_,hn',_,_,hAsq,_⟩:=L40a_m53 hn hs
 have hn0:100≤(n:ℝ):=by linarith only[hn',hL]
 have hw:10000≤W:=(L40a_m42 hn).1
 have hW:=L40a_m215 hw
 have hw':=L40a_m214 hw
 have hμ0:0≤ nu n A:=by unfold nu; positivity
 have ha:1≤(A:ℝ):=L40a_m237 hA
 have ha':(A:ℝ)≤W:=by
  change (A:ℝ)^2≤W at hAsq
  nlinarith only[ha,hAsq]
 have hm:(n:ℝ)-m≤2*nu n A*W:=
  (L40a_m88 H A hH).2.trans (L40a_m226 ha' (by positivity))
 refine ⟨hn0,L40a_m236 hw,ha',hAsq,?_,hm,?_,?_⟩
 ·let u:=powN n (-1/250)
  obtain ⟨hu,_,hμ',_,_,hu',_⟩:=L40a_m86 hn hs 0 le_rfl (by unfold powN; positivity)
  have hb:W*u≤1/4:=by
   have h0:W≤W^999:=by simpa using L40a_m228 hW (show 1≤999 by decide)
   change 0< u at hu
   change W^999*u≤_ at hu'
   linarith only[L40a_m225 h0 hu.le,hu',he]
  have h1:nu n A≤ u*n:=hμ'
  linarith only[hm,L40a_m225 h1 hw'.le,
   L40a_m225 hb (Nat.cast_nonneg (α:=ℝ) n)]
 ·let J:=H∪(P∪Q)
  have hJ:(J.card:ℝ)≤4*n:=by
   have hj:J.card≤H.card+(n+n):=by
    have h1:=card_union_le H (P∪Q)
    have h₂:=card_union_le P Q
    unfold J
    omega
   have h3:(J.card:ℝ)≤H.card+((n:ℝ)+n):=mod_cast hj
   linarith only[h3,hH.1,hμ]
  have hj (U) (hu:U∈J):U.card≤A:=by
   rcases mu.mp hu with h | h
   ·exact (hH.2.1 _ h).1.le
   rcases mu.mp h with h | h
   ·exact (hp2 _ h).trans (Nat.sub_le A 1)
   exact (hq2 _ h).trans (Nat.sub_le A 1)
  have h1:=mul_le_mul hJ (pow_le_pow_left₀ (by positivity) hA' 2)
   (sq_nonneg _) (by positivity)
  have ht:36*(L n)^2≤W:=by
   have hL1:=L40a_m215 hL
   refine le_trans ?_ (L40a_m42 hn).2.1
   linarith only[L40a_m225 hL (sq_nonneg (L n)),
    L40a_m228 hL1 (show 3≤10 by decide),sq_nonneg (L n)]
  refine (L40a_m44 J A hj).trans (h1.trans ?_)
  linarith only[L40a_m226 ht (Nat.cast_nonneg (α:=ℝ) n)]
 intro a
 have h1:((F.filter (fun e=> a∈e)).card:ℝ)≤1102*A:=by
  unfold F
  exact_mod_cast L40a_m87 H P Q A hH hp1 hq1 hp2 hq2 a
 rw[sq]
 exact h1.trans (mul_le_mul (by linarith only[hw]) ha' (by positivity) hw'.le)
lemma L40a_m97
  (R:Block n) (F:Fam n) (hf:F⊆pairs R) (s:ℕ)
  (hs0:4≤ s) (hs1:s≤A)
  (hn':100≤(n:ℝ)) (hm:(n:ℝ)≤2*R.card)
  (hh0:1000≤ powN n (1/1000000))
  (hc:(F.card:ℝ)≤ n*powN n (1/1000000))
  (hd:∀a,((F.filter (fun e=> a∈e)).card:ℝ)≤(powN n (1/1000000))^2)
  (h:ℝ) (hh:|h|≤(L n)^10/n):
  let W:=powN n (1/1000000)
  let p:=exp h/(exp h+1)
  let f:=d s*h/2+d s*F.card/d R.card
  let z:=fun U=> if (pairs U∩F).card≤1 then p^(pairs U\F).card else 0
  |f|≤W^3/n∧
  |(∑U∈R.powersetCard s,z U) - nu R.card s*(1+f)|≤
   nu R.card s*(W^13/(n:ℝ)^2):=by
 intro W p f z
 have hp:=L40a_m211 hn'
 have hW:1000≤W:=hh0
 have hW':=L40a_m212 hW
 have hm':R.card≤ n:=by simpa using clc (subset_univ R)
 have hM:=(L40a_m91 R.card hn' hm hm').1
 have ha:(A:ℝ)^2≤W:=(L40a_m53 hn hs).2.2.2.2.1
 have hs':(s:ℝ)≤W:=by
  have hsa:(s:ℝ)≤A:=mod_cast hs1
  have hsb:4≤(s:ℝ):=mod_cast hs0
  nlinarith only[ha,hsa,hsb]
 have hd':d s≤ d A:=Nat.cast_le.mpr (Nat.choose_le_choose 2 hs1)
 have hd0:0≤ d s:=by unfold d; positivity
 have hd1:d s≤W:=hd'.trans ((show d A≤(A:ℝ)^2 by
  unfold d; exact_mod_cast Nat.choose_le_pow A 2).trans ha)
 have hh':|h|≤W/n:=
  hh.trans (L40a_m227 (L40a_m42 hn).2.1 hp.le)
 have ht:=L40a_m60 hn hs h hh
 obtain ⟨h1,h₂⟩:=L40a_m93 n (d R.card) F.card (d s) h W hp hW hM
  (by positivity) hc hd0 hd1 hh'
 have hz:=L40a_m85 R s F hn' hm W (L40a_m235 hW) hs0 hs' hf hc hd h
  ht.1 ((L40a_m225 hd' (abs_nonneg h)).trans ht.2.2)
 have hy:1+f=1+d s*h/2+d s*F.card/d R.card:=by unfold f; ring
 refine ⟨h1,?_⟩
 rw[hy]
 exact hz.trans (L40a_m226 h₂ (by unfold nu; positivity))
lemma L40a_m98
  (F:Fam n) (hf:F⊆pairs univ)
  (hn':100≤(n:ℝ)) (hw:1000≤ powN n (1/1000000))
  (hc:(F.card:ℝ)≤ n*powN n (1/1000000))
  (hd:∀a,((F.filter (fun e=> a∈e)).card:ℝ)≤(powN n (1/1000000))^2)
  (h:ℝ) (hh:|h|≤(L n)^10/n):
  let W:=powN n (1/1000000)
  let p:=exp h/(exp h+1)
  let z:=fun U=> if (pairs U∩F).card≤1 then p^(pairs U\F).card else 0
  |(∑U∈(univ:Block n).powersetCard A,z U) - nu n A|≤
   W^14*powN n (-1/250):=by
 intro W p z
 have hA:=(L40a_m41 hn hs).1
 have hm:(n:ℝ)≤2*((univ:Block n).card:ℝ):=by
  rw[card_univ,Fintype.card_fin]; linarith only[hn']
 have hg:=L40a_m97 hn hs univ F hf A (by omega) le_rfl hn' hm hw hc hd h hh
 simp only[card_univ,Fintype.card_fin] at hg
 have hμ:=(L40a_m86 hn hs 0 le_rfl (by unfold powN; positivity)).2.2.1
 exact L40a_m94 (nu n A) W n _ _ _ (L40a_m234 hn') hw
  (by unfold nu; positivity) hμ hg.1 hg.2
lemma L40a_m99
  (R:Block n) (F:Fam n) (hf:F⊆pairs univ)
  (hn':100≤(n:ℝ)) (hw:1000≤ powN n (1/1000000))
  (hm:(n:ℝ)≤2*R.card) (hm':(n:ℝ)-R.card≤2*nu n A*powN n (1/1000000))
  (hc:(F.card:ℝ)≤ n*powN n (1/1000000))
  (hd:∀a,((F.filter (fun e=> a∈e)).card:ℝ)≤(powN n (1/1000000))^2)
  (q h:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x))
  (hh:|h|≤(L n)^10/n):
  let W:=powN n (1/1000000)
  let B:=A-1
  let V:=nu R.card B
  let p:=exp h/(exp h+1)
  let z:=fun U=> if (pairs U∩F).card≤1 then p^(pairs U\F).card else 0
  |(1-exp (-q))*(∑U∈R.powersetCard B,z U) -
   (q*V - q^2*V/2+q*V*d B*(h/2+F.card/d n))|≤W^16*powN n (-1/250):=by
 intro W B V p z
 let X:=F∩pairs R
 let a:=d B*h/2+d B*X.card/d R.card
 let b:=d B*h/2+d B*F.card/d n
 have hR:R.card≤ n:=by simpa using clc (subset_univ R)
 have hA:=(L40a_m41 hn hs).1
 obtain ⟨_,_,_,_,ha,hN⟩:=L40a_m53 hn hs
 obtain ⟨hx,hx1,hx2,hx3,hx4⟩:=L40a_m89 R F hf W hd
 have hB:=L40a_m238 hA
 have hBA:B≤A:=Nat.sub_le _ _
 have hXX:(X.card:ℝ)≤F.card:=Nat.cast_le.mpr hx1
 have hd':d B≤W:=by
  apply le_trans _ ha
  unfold d
  exact_mod_cast (Nat.choose_le_pow B 2).trans (Nat.pow_le_pow_left hBA 2)
 obtain ⟨hM,hMN,hMN'⟩:=L40a_m91 R.card hn' hm hR
 obtain ⟨hμ,hV,_,_,hqV⟩:=L40a_m54 hn hs R.card hR q hq hq'
 obtain ⟨_,hu,hμ',hqu,hq2,_,hW⟩:=L40a_m86 hn hs q hq hq'
 have h0:|a-b|≤W^5*nu n A/(n:ℝ)^2:=by
  rw[show a-b=d B*X.card/d R.card - d B*F.card/d n by unfold a b; ring]
  exact L40a_m92 n R.card (d n) (d R.card) F.card X.card (d B) W (nu n A)
   (L40a_m211 hn') hw (Nat.cast_le.mpr hR) hμ hm' hN hM hMN hMN'
   (by positivity) hXX hc hx2 (by unfold d; positivity) hd'
 have hg:=L40a_m97 hn hs R X hx B hB hBA hn' hm hw (hXX.trans hc) hx3 h hh
 have he:(∑U∈R.powersetCard B,z U)=
   ∑U∈R.powersetCard B,if (pairs U∩X).card≤1 then p^(pairs U\X).card else 0:=by
  apply sum_congr rfl
  intro U hU
  obtain ⟨h1,h₂⟩:=hx4 U (mc.mp hU).1
  unfold z X
  rw[h1,h₂]
 rw[he,show q*V*d B*(h/2+F.card/d n)=q*V*b by unfold b; ring]
 exact L40a_m95 q V W n (nu n A) _ _ a b (L40a_m234 hn') hw hu hμ hμ'
  hq (hqu.trans hW) hV hqV hqu hq2 hg.1 h0 hg.2
lemma L40a_m105
  (F D:Fam n) (hd':(D.card:ℝ)≤2*n)
  (hu:∀U∈D,U.card=A-1∧pairs U⊆F)
  (hd:∀a,((F.filter (fun e=> a∈e)).card:ℝ)≤(powN n (1/1000000))^2)
  (h:ℝ) (hh:|h|≤(L n)^10/n):
  let B:=A-1
  let J:=(univ:Block n).powersetCard A
  let Z:=J.filter (fun V=>∃U∈D,U⊆V∧pairs V∩F=pairs U)
  let p:=exp h/(exp h+1)
  |Z.card*p^B - (D.card:ℝ)*n/pwr B|≤4*(powN n (1/1000000))^4/n:=by
 intro B J Z p
 let W:=powN n (1/1000000)
 have ht:10000≤W:=(L40a_m42 hn).1
 have hw:=L40a_m215 ht
 have hw0:=L40a_m214 ht
 have hA:=(L40a_m41 hn hs).1
 have ha:B+1=A:=(L40a_m216 hA).symm
 have hb:=L40a_m238 hA
 have hAsq:(A:ℝ)^2≤W:=(L40a_m53 hn hs).2.2.2.2.1
 have hB:(B:ℝ)≤W:=by
  have hh0:(4:ℝ)≤B:=mod_cast hb
  have hh1:(B:ℝ)≤A:=mod_cast (Nat.sub_le A 1)
  nlinarith only[hh0,hh1,hAsq]
 have hz:=L40a_m102 D F B hb hu W hw hB hd
 rw[ha] at hz
 have hn0:=(L40a_m40 hn).1
 have hp:(0:ℝ)< n:=zero_lt_one.trans hn0
 have hh':|h|≤W/n:=
  hh.trans (L40a_m227 (L40a_m42 hn).2.1 hp.le)
 obtain ⟨hh0,hh1,_⟩:=L40a_m60 hn hs h hh
 have h0:|(2*p)^B-1|≤2*W^2/n:=by
  refine (L40a_m103 B h hh0 hh1 (by omega)).trans ?_
  rw[mul_assoc,mul_div_assoc,sq,mul_div_assoc W]
  exact L40a_m226 (mul_le_mul hB hh' (abs_nonneg _) hw0.le) (by norm_num)
 have h1:=L40a_m104 n (pwr B) D.card Z.card W ((2*p)^B) hp
  (by unfold pwr; positivity) (by positivity) hd' hw (by positivity) hz.1 hz.2
  (L40a_m59 hn hs) h0
 have he:(2*p)^B/pwr B=p^B:=by
  unfold pwr
  rw[mul_pow]
  field_simp
 rwa [he] at h1
lemma L40a_m113
  (H P Q:Fam n) (hH:regular n A H)
  (hp:P.card≤ n) (hq:Q.card≤ n) (hp1:disj P) (hq1:disj Q)
  (hp2:∀U∈P,U.card≤A-1) (hq2:∀U∈Q,U.card≤A-1)
  (q h:ℝ) (hq0:0≤ q) (hq':q≤(L n)^10*powN n (-x))
  (hh:|h|≤(L n)^10/n):
  let B:=A-1
  let R:=leftV H
  let V:=nu R.card B
  let F:=inside (H∪(P∪Q))
  let f:=(F.card:ℝ)
  let lpart:=L40a_m220 B P Q
  let rpart:=L40a_m233 B P Q
  let b:=(num P (fun U=>U.card=B∧∀W∈Q,4*(U∩W).card≤3*B)+
   num Q (fun W=>W.card=B∧∀U∈P,4*(U∩W).card≤3*B))*n/pwr B
  let T:=L40a_m222 A B H (P∪Q) R
  let E0:=L40a_m219 B F
  let K:=L40a_m221 A T F (lpart∪rpart) E0
  let p:=L40a_m218 n B q h
  let S0:=nu n A+q*V - q^2*V/2+q*V*d B*(h/2+f/d n)+b
  |(∑U∈K,allOn p (E0 U))-S0|≤ eps n/800:=by
 intro B R V F f lpart rpart b T E0 K p S0
 let X:=(univ:Block n).powersetCard A
 let Y:=R.powersetCard B
 let D:=lpart∪rpart
 let Z:=X.filter (fun V=>∃U∈D,U⊆V∧pairs V∩F=pairs U)
 let t:=exp h/(exp h+1)
 let β:=1-exp (-q)
 let z:=fun U=> if (pairs U∩F).card≤1 then t^(pairs U\F).card else 0
 let X0:=X.filter (fun U=>(pairs U∩F).card≤1)
 let Y0:=Y.filter (fun U=>(pairs U∩F).card≤1)
 have hA:=(L40a_m41 hn hs).1
 have hB:=L40a_m238 hA
 have hAB:A=B+1:=L40a_m216 hA
 have hF:F⊆pairs univ:=L40a_m22 _
 obtain ⟨hD,hD',hD3⟩:=L40a_m111 H P Q B hB hp hq
 have hD2 (U) (hu:U∈D):U.card=B:=(hD3 U hu).1
 obtain ⟨hZ,hb0⟩:=L40a_m107 (P∪Q) H D A B hAB hB R hD2
 change K=X0∪Y0∪Z∧Disjoint X0 Y0∧Disjoint (X0∪Y0) Z at hb0
 have h1:(∑U∈X0,allOn p (E0 U))=∑U∈X,z U:=by
  have hh1:=L40a_m109 X A B (fun _ hu=>(mc.mp hu).2)
   F hB t β
  rw[if_neg (L40a_m217 hA),one_mul] at hh1
  exact hh1
 have h₂:(∑U∈Y0,allOn p (E0 U))=β*∑U∈Y,z U:=by
  have hh2:=L40a_m109 Y B B (fun _ hu=>(mc.mp hu).2)
   F hB t β
  rw[if_pos rfl] at hh2
  exact hh2
 have h3:(∑U∈Z,allOn p (E0 U))=Z.card*t^B:=
  L40a_m110 A B hAB hB D Z F hZ hD2 t β
 have hsum:(∑U∈K,allOn p (E0 U))=
   (∑U∈X,z U)+β*(∑U∈Y,z U)+Z.card*t^B:=by
  rw[hb0.1,sum_union hb0.2.2,sum_union hb0.2.1,h1,h₂,h3]
 have hS:S0=nu n A+(q*V - q^2*V/2+q*V*d B*(h/2+f/d n))+
   (D.card:ℝ)*n/pwr B:=by
  have h0:(D.card:ℝ)*n/pwr B=b:=by
   unfold D
   rw[hD']
  rw[h0]
  unfold S0
  ring
 obtain ⟨hn',hw,_,_,hm,hm',hc,hd⟩:=L40a_m96 hn hs H P Q hH hp hq hp1 hq1 hp2 hq2
 have hD0:(D.card:ℝ)≤2*n:=by
  have hx:(D.card:ℝ)≤(n:ℝ)+n:=mod_cast hD
  linarith only[hx]
 rw[hsum,hS]
 apply L40a_m112 hn
 ·exact L40a_m98 hn hs F hF hn' hw hc hd h hh
 ·exact L40a_m99 hn hs R F hF hn' hw hm hm' hc hd q h hq0 hq' hh
 exact L40a_m105 hn hs F D hD0 hD3 hd h hh
lemma L40a_m129
  (s:ℕ) (hs0:2≤ s) (hs1:s≤A)
  (h:ℝ) (hh:|h|≤(L n)^10/n):
  let W:=powN n (1/1000000)
  let u:=powN n (-1/250)
  let p:=exp h/(exp h+1)
  let a:=(2:ℝ)^(-d s)
  |p^(s.choose 2)-a|≤W^14*u*a:=by
 intro W u p a
 have hn1:=(L40a_m40 hn).1
 have hp:=zero_lt_one.trans hn1
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw1:=L40a_m215 hw
 have hw0:=L40a_m214 hw
 obtain ⟨hh0,_,hh'⟩:=L40a_m60 hn hs h hh
 have hd:d s≤ d A:=Nat.cast_le.mpr (Nat.choose_le_choose 2 hs1)
 have hd':d A≤W:=by
  apply le_trans _ (L40a_m53 hn hs).2.2.2.2.1
  unfold d
  exact_mod_cast Nat.choose_le_pow _ _
 have h0:|(2*p)^(s.choose 2)-1|≤2*d s*|h|:=
  L40a_m103 (s.choose 2) h hh0
   ((L40a_m225 hd (abs_nonneg h)).trans hh')
   (Nat.choose_pos hs0)
 have hu:1/(n:ℝ)≤ u:=
  (div_le_iff₀ hp).mpr (L40a_m86 hn hs 0 le_rfl (by unfold powN; positivity)).2.1
 have h1:2*d s*|h|≤W^14*u:=by
  have hh1:|h|≤W/n:=
   hh.trans (L40a_m227 (L40a_m42 hn).2.1 hp.le)
  calc
   _≤2*W*(W/n):=
    mul_le_mul (L40a_m226 (hd.trans hd') (by norm_num))
     hh1 (abs_nonneg _) (by positivity)
   _=(2*W^2)*(1/n):=by ring
   _≤_:=by
    apply mul_le_mul _ hu (by positivity) (by positivity)
    linarith only[L40a_m225 hw (sq_nonneg W),sq_nonneg W,
     L40a_m228 hw1 (by decide:3≤14)]
 have ha:0≤ a:=by unfold a; positivity
 have he:p^(s.choose 2)-a=((2*p)^(s.choose 2)-1)*a:=by
  unfold a d
  rw[rpow_neg L40a_m229,rpow_natCast,mul_pow]
  field_simp
 rw[he,abs_mul,abs_of_nonneg ha]
 exact L40a_m225 (h0.trans h1) ha
lemma L40a_m130 (q h:ℝ)
  (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x)) (hh:|h|≤(L n)^10/n):
  let W:=powN n (1/1000000)
  let u:=powN n (-1/250)
  let t:=W^14*u
  let B:=A-1
  let p:=exp h/(exp h+1)
  let β:=1-exp (-q)
  0≤ t∧100*t≤1∧|β-q|≤ t*q∧|exp (-h)-1|≤ t*1∧
   |(1-p^(B.choose 2))-1|≤ t*1:=by
 intro W u t B p β
 have hn1:=(L40a_m40 hn).1
 have hp:=zero_lt_one.trans hn1
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw1:=L40a_m215 hw
 have hw0:=L40a_m214 hw
 obtain ⟨hu,hu1,_,hqu,_,h0,h1⟩:=L40a_m86 hn hs q hq hq'
 change 0< u at hu
 change W^999*u≤_ at h0
 have hu2:1/(n:ℝ)≤ u:=(div_le_iff₀ hp).mpr hu1
 have hq1:=hqu.trans h1
 have ht:2*W*u≤ t:=by
  apply L40a_m225 _ hu.le
  linarith only[L40a_m225 hw hw0.le,hw0,
   L40a_m228 hw1 (by decide:2≤14)]
 have hW:W/(n:ℝ)≤ t:=by
  rw[div_eq_mul_inv,←one_div]
  linarith only[ht,L40a_m226 hu2 hw0.le,show 0≤W*u by positivity]
 have hA:=(L40a_m41 hn hs).1
 have hB:=L40a_m238 hA
 obtain ⟨hh0,_,hh2⟩:=L40a_m60 hn hs h hh
 refine ⟨by unfold t; positivity,?_,?_,?_,?_⟩
 ·have hh:t≤W^999*u:=
   L40a_m225 (L40a_m228 hw1 (by decide:14≤999)) hu.le
  linarith only[hh,h0,(L40a_m40 hn).2.2.2.2.2]
 ·have hβ:|β-q+q^2/2|≤ q^3/4:=(L40a_m34 q hq hq1).2.2
  have hqt:q≤ t:=by
   change q≤W*u at hqu
   linarith only[ht,hqu,hq]
  rw[abs_le] at hβ ⊢
  constructor<;> linarith only[hβ,L40a_m226 hq1 (sq_nonneg q),
   L40a_m225 hqt hq,sq_nonneg q]
 ·have hh1:|h|≤W/n:=
   hh.trans (L40a_m227 (L40a_m42 hn).2.1 hp.le)
  have he:=abs_exp_sub_one_le (show |-h|≤1 by rw[abs_neg]; linarith only[hh0])
  rw[abs_neg] at he
  rw[div_eq_mul_inv,←one_div] at hh1
  linarith only[ht,he,hh1,L40a_m226 hu2 hw0.le]
 ·have hp':0≤ p:=by unfold p; positivity
  have hb:B≤B.choose 2:=by
   have he:B.choose 2*2=B*(B-1):=by simpa using Nat.choose_succ_right_eq B 1
   have h':=Nat.mul_le_mul_left B (show 3≤B-1 by omega)
   omega
  have h3:p^(B.choose 2)≤2/pwr B:=by
   have hd:d B≤ d A:=Nat.cast_le.mpr (Nat.choose_le_choose 2 (Nat.sub_le A 1))
   have hx:(2*p)^(B.choose 2)≤2:=(L40a_m39 h hh0 (B.choose 2)
    ((L40a_m225 hd (abs_nonneg h)).trans hh2)).2.1
   rw[mul_pow] at hx
   unfold pwr
   rw[le_div_iff₀ (by positivity),mul_comm]
   exact (L40a_m225 (L40a_m228 L40a_m230 hb)
    (pow_nonneg hp' _)).trans hx
  have h4:W/(n:ℝ)^2≤W/n:=
   div_le_div_of_nonneg_left hw0.le hp (by nlinarith only[hn1])
  have h5:p^(B.choose 2)≤ t:=h3.trans ((L40a_m59 hn hs).trans (h4.trans hW))
  rw[abs_le]
  constructor<;> linarith only[h5,pow_nonneg hp' (B.choose 2)]
lemma L40a_m133
  (R:Block n) (F:Fam n) (hf:F⊆pairs univ)
  (hn':100≤(n:ℝ)) (hw:1000≤ powN n (1/1000000))
  (hm:(n:ℝ)≤2*R.card) (hm':(n:ℝ)-R.card≤2*nu n A*powN n (1/1000000))
  (hc:(F.card:ℝ)≤ n*powN n (1/1000000)):
  let W:=powN n (1/1000000)
  let u:=powN n (-1/250)
  let t:=W^14*u
  let B:=A-1
  let X:=L40a_m223 A R F
  let Y:=L40a_m223 B R F
  let C:=∑U∈Y,∑V∈Y,if (pairs V∩pairs U).card=1 then (1:ℝ) else 0
  let M:=(R.card.choose B:ℝ)
  let I:=M*(M*d B*d B/d n)
  |(X.card:ℝ)-(n.choose A:ℝ)|≤ t*(n.choose A:ℝ)∧|C-I|≤ t*I:=by
 intro W u t B X Y C M I
 have hw0:=L40a_m212 hw
 have hw1:=L40a_m213 hw
 have hA:=(L40a_m41 hn hs).1
 have ha:1≤(A:ℝ):=L40a_m237 hA
 have hb:=L40a_m238 hA
 have hba:B≤A:=Nat.sub_le _ _
 have hAsq:(A:ℝ)^2≤W:=(L40a_m53 hn hs).2.2.2.2.1
 have hA1:(A:ℝ)≤W:=by nlinarith only[ha,hAsq]
 have hA2:d A≤W:=
  (show d A≤(A:ℝ)^2 by unfold d; exact_mod_cast Nat.choose_le_pow A 2).trans hAsq
 have hB1:(B:ℝ)≤W:=(Nat.cast_le.mpr hba).trans hA1
 have hB2:d B≤W:=
  (Nat.cast_le.mpr (Nat.choose_le_choose 2 hba)).trans hA2
 obtain ⟨hu,hu1,hμ,_⟩:=L40a_m86 hn hs 0 le_rfl (by unfold powN; positivity)
 change 0< u at hu
 have hm₀:(n:ℝ)-R.card≤2*(u*n)*W:=hm'.trans
  (L40a_m225 (L40a_m226 hμ L40a_m229) hw0.le)
 have hr:R.card≤ n:=by simpa using clc (subset_univ R)
 obtain ⟨h1,h₂,h3⟩:=L40a_m91 R.card hn' hm hr
 constructor
 ·obtain ⟨hx,hx'⟩:=L40a_m118 R F A hf (L40a_m248 hA) hn' W u hw hu1 hm₀ hA1 hA2 hc
  change (X.card:ℝ)≤(n.choose A:ℝ) at hx
  rw[abs_of_nonpos (by linarith only[hx]:(X.card:ℝ)-(n.choose A:ℝ)≤0),
   show -((X.card:ℝ)-(n.choose A:ℝ))=(n.choose A:ℝ)-X.card by ring,mul_comm t]
  exact hx'.trans (L40a_m226
   (L40a_m225 (L40a_m228 hw1 (show 4≤14 by decide)) hu.le)
    (by positivity))
 obtain ⟨hC,hC'⟩:=L40a_m120 R F B hb hn' hm W hw hB2 hB1 hc
 have hn2:=(L40a_m40 hn).2.2.2.1
 have hd:1≤ d B:=by
  unfold d
  exact_mod_cast (show 1≤B.choose 2 from Nat.choose_pos (by omega))
 exact L40a_m122 n R.card (d R.card) (d n) M C (d B) W u
  (L40a_m211 hn') hw hu1 hm₀ h1 hn2 h₂ h3 (by unfold M; positivity) hd hC hC'
lemma L40a_m134
  (R:Block n) (q:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x)):
  let W:=powN n (1/1000000)
  let B:=A-1
  let D:=q*A*nu n A+(q*nu R.card B*d B)^2/(2*d n)
  D≤3*W^6∧100*(W^14*powN n (-1/250))*D≤ eps n/3200:=by
 intro W B D
 have hn1:=(L40a_m40 hn).1
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw0:=L40a_m214 hw
 have hw1:=L40a_m215 hw
 have hA:=(L40a_m41 hn hs).1
 have ha:1≤(A:ℝ):=L40a_m237 hA
 have hba:B≤A:=Nat.sub_le _ _
 obtain ⟨_,_,_,_,hsq,hN⟩:=L40a_m53 hn hs
 change (A:ℝ)^2≤W at hsq
 have hA1:(A:ℝ)≤W:=by nlinarith only[ha,hsq]
 have hA2:d A≤W:=
  (show d A≤(A:ℝ)^2 by unfold d; exact_mod_cast Nat.choose_le_pow A 2).trans hsq
 have hB2:d B≤W:=
  (Nat.cast_le.mpr (Nat.choose_le_choose 2 hba)).trans hA2
 have hr:R.card≤ n:=by simpa using clc (subset_univ R)
 obtain ⟨hm,hV,_,hμ,hv⟩:=L40a_m54 hn hs R.card hr q hq hq'
 have hμ':=(L40a_m41 hn hs).2.2
 have he:D≤3*W^6:=(L40a_m72 (d n) n A (nu n A) (nu R.card B) q (d A) (d B)
  W hn1.le hw1 hN (by positivity) hA1 hm hμ' hq hV hv hμ (by unfold d; positivity)
   hA2 (by unfold d; positivity) hB2).2
 refine ⟨he,?_⟩
 let u:=powN n (-1/250)
 have hu:0< u:=by unfold u powN; positivity
 have h1:9600*W^20≤W^1000:=L40a_m250 hw (by norm_num) (by decide)
 change 100*(W^14*u)*D≤_
 have h₂:W^1000*u≤ eps n/100:=(L40a_m15 hn).2
 linarith only[L40a_m225 h1 hu.le,h₂,
  L40a_m226 he (by positivity:0≤W^14*u)]
lemma L40a_m135
  (R:Block n) (F:Fam n) (hf:F⊆pairs univ)
  (hn':100≤(n:ℝ)) (hw:1000≤ powN n (1/1000000))
  (hm:(n:ℝ)≤2*R.card) (hm':(n:ℝ)-R.card≤2*nu n A*powN n (1/1000000))
  (hc:(F.card:ℝ)≤ n*powN n (1/1000000))
  (q h:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x)) (hh:|h|≤(L n)^10/n):
  let B:=A-1
  let X:=L40a_m223 A R F
  let Y:=L40a_m223 B R F
  let C:=∑U∈Y,∑V∈Y,if (pairs V∩pairs U).card=1 then (1:ℝ) else 0
  let p:=exp h/(exp h+1)
  let β:=1-exp (-q)
  let a:=p^(A.choose 2)*β*(1-p^(B.choose 2))
  let b:=(β*p^(B.choose 2))^2*exp (-h)
  let D:=q*A*nu n A+(q*nu R.card B*d B)^2/(2*d n)
  |X.card*((A:ℝ)*a)+C*(b/2)-D|≤ eps n/3200:=by
 intro B X Y C p β a b D
 let M:=(R.card.choose B:ℝ)
 let I:=M*(M*d B*d B/d n)
 have hA:=(L40a_m41 hn hs).1
 have hb:=L40a_m238 hA
 have hN:=(L40a_m40 hn).2.2.1
 obtain ⟨hx,hc'⟩:=L40a_m133 hn hs R F hf hn' hw hm hm' hc
 obtain ⟨ht,ht',hβ,he,hy'⟩:=L40a_m130 hn hs q h hq hq' hh
 have h1:=L40a_m129 hn hs A (by omega) le_rfl h hh
 have h₂:=L40a_m129 hn hs B (by omega) (by omega) h hh
 have hI:0≤I:=by unfold I M; unfold d; positivity
 have h3:=L40a_m132 _ A (n.choose A) I C X.card _ _ q _ _ β _
  ht ht' (by positivity) (by positivity) hI (by positivity) (by positivity) hq
  hx hc' h1 h₂ hβ he hy'
 have h4:(n.choose A:ℝ)*A*(2:ℝ)^(-d A)*q+
   I*(q*(2:ℝ)^(-d B))^2/2=D:=by
  unfold D nu I M
  field_simp
 dsimp only at h3
 rw[h4] at h3
 exact h3.trans (L40a_m134 hn hs R q hq hq').2
lemma L40a_m136
  (H P Q:Fam n) (hH:regular n A H)
  (hp:P.card≤ n) (hq:Q.card≤ n) (hp1:disj P) (hq1:disj Q)
  (hp2:∀U∈P,U.card≤A-1) (hq2:∀U∈Q,U.card≤A-1)
  (q h:ℝ) (hq0:0≤ q) (hq':q≤(L n)^10*powN n (-x))
  (hh:|h|≤(L n)^10/n):
  let B:=A-1
  let R:=leftV H
  let V:=nu R.card B
  let F:=inside (H∪(P∪Q))
  let lpart:=L40a_m220 B P Q
  let rpart:=L40a_m233 B P Q
  let T:=L40a_m222 A B H (P∪Q) R
  let E0:=L40a_m219 B F
  let K:=L40a_m221 A T F (lpart∪rpart) E0
  let p:=L40a_m218 n B q h
  let X:=L40a_m223 A R F
  let Y:=L40a_m223 B R F
  let contained:=fun U V=>U∈X∧V∈Y∧V⊆U
  let share:=fun U V=>U∈Y∧V∈Y∧(pairs V∩pairs U).card=1
  let S:=fun U V=> contained U V∨contained V U∨share U V
  let D0:=q*A*nu n A+(q*V*d B)^2/(2*d n)
  ∀(m:ℕ) (z:Fin m→Block n),Function.Injective z→ univ.image z=K→
   let E:=fun i=>E0 (z i)
   let J:=(univ:Finset (Fin m×Fin m)).filter
    fun ij=> ij.1< ij.2∧¬Disjoint (E ij.1) (E ij.2)
   let cov:=fun ij:Fin m×Fin m=>
    allOn p (E ij.1∪E ij.2) - allOn p (E ij.1)*allOn p (E ij.2)
   let D:=J.filter (fun ij=>S (z ij.1) (z ij.2))
   |(∑ij∈D,cov ij)-D0|≤ eps n/3200:=by
 intro B R V F lpart rpart T E0 K p X Y contained share S D0 m z hz him E J cov D
 let t:=exp h/(exp h+1)
 let β:=1-exp (-q)
 let a:=t^(A.choose 2)*β*(1-t^(B.choose 2))
 let b:=(β*t^(B.choose 2))^2*exp (-h)
 let C:=∑U∈Y,∑V∈Y,if (pairs V∩pairs U).card=1 then (1:ℝ) else 0
 have hA:=(L40a_m41 hn hs).1
 have hB:=L40a_m238 hA
 have hAB:A=B+1:=L40a_m216 hA
 have hF:F⊆pairs univ:=L40a_m22 _
 have hP (U) (hu:U∈P∪Q):pairs U⊆F:=
  fun _ h'=> mbu.mpr ⟨U,mu.mpr (Or.inr hu),h'⟩
 have hH1 (U) (hu:U∈H):pairs U⊆F:=
  fun _ h'=> mbu.mpr ⟨U,mu.mpr (Or.inl hu),h'⟩
 have hfree (U) (hf:Disjoint (pairs U) F)
   (hu:U.card=A∨U.card=B) (hr:U⊆R):U∈K:=by
  have he:(pairs U∩F).card≤1:=by
   rw[disjoint_iff_inter_eq_empty.mp hf]; simp
  obtain ⟨h0,h1⟩:=L40a_m106 U F A B hAB hB hu (Or.inl he)
  apply mf.mpr
  refine ⟨?_,h1,Or.inl he⟩
  apply mu.mpr
  rcases hu with hu | hu
  ·exact Or.inl (msd.mpr ⟨mc.mpr
    ⟨subset_univ _,hu⟩,fun h=> h0 (hH1 U h)⟩)
  exact Or.inr (msd.mpr ⟨mc.mpr
   ⟨hr,hu⟩,fun h=> h0 (hP U h)⟩)
 have hX:X⊆K:=by
  intro U hu
  obtain ⟨hx,hy⟩:=mf.mp hu
  obtain ⟨hr,hc⟩:=mc.mp hx
  exact hfree U hy (Or.inl hc) hr
 have hY:Y⊆K:=by
  intro U hu
  obtain ⟨hx,hy⟩:=mf.mp hu
  obtain ⟨hr,hc⟩:=mc.mp hx
  exact hfree U hy (Or.inr hc) hr
 have hx (U) (hu:U∈X):U.card=A∧∀V∈U.powersetCard B,V∈Y:=by
  obtain ⟨hx,hy⟩:=mf.mp hu
  obtain ⟨hr,hc⟩:=mc.mp hx
  refine ⟨hc,?_⟩
  intro V hv
  obtain ⟨hs,hb⟩:=mc.mp hv
  refine mf.mpr ⟨mc.mpr ⟨hs.trans hr,hb⟩,?_⟩
  apply disjoint_of_subset_left _ hy
  intro e he
  obtain ⟨he,hc⟩:=mc.mp he
  exact mc.mpr ⟨he.trans hs,hc⟩
 have hy (U) (hu:U∈Y):U.card=B:=
  (mc.mp (mf.mp hu).1).2
 obtain ⟨hn',hw,_,_,hm,hm',hc,hd⟩:=L40a_m96 hn hs H P Q hH hp hq hp1 hq1 hp2 hq2
 have heq:(∑ij∈D,cov ij)=X.card*((A:ℝ)*a)+C*(b/2):=by
  refine L40a_m128 K X Y A B hAB hX hY hx hy a b E0 p z hz him ?_ ?_
  ·rintro U V ⟨hu,hv,hv'⟩
   have he:=L40a_m126 F B hB t β U V (mf.mp hu).2
    (mf.mp hv).2 ((hx _ hu).1.trans hAB) (hy _ hv) hv'
   unfold a
   rw[hAB]
   exact he
  rintro U V ⟨hu,hv,huv⟩
  exact L40a_m127 F B hB h β U V (mf.mp hu).2
   (mf.mp hv).2 (hy _ hu) (hy _ hv) huv
 rw[heq]
 exact L40a_m135 hn hs R F hF hn' hw hm hm' hc q h hq0 hq' hh
lemma L40a_m140
  (q h:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x))
  (hh:|h|≤(L n)^10/n):
  let B:=A-1
  let p:=L40a_m218 n B q h
  (∀e,0≤ p e∧p e≤3/4)∧
  (∀e,e.card=2→1/4≤ p e):=by
 intro B p
 have h0:=(L40a_m60 hn hs h hh).1
 have h1:=abs_le.mp h0
 have h₂:h^2≤(1/4:ℝ)^2:=by
  rw[←sq_abs h]
  exact pow_le_pow_left₀ (abs_nonneg _) h0 2
 have he:=abs_le.mp (abs_exp_sub_one_sub_id_le (show |h|≤1 by linarith only[h0]))
 have ht:0< exp h+1:=by positivity
 have hb:=L40a_m240 (L40a_m41 hn hs).1
 have hq1:q≤3/4:=by
  obtain ⟨hu,_,_,h3,_,h4,_⟩:=L40a_m86 hn hs q hq hq'
  have hw:=L40a_m215 (L40a_m42 hn).1
  have h5:powN n (1/1000000)≤(powN n (1/1000000))^999:=by
   simpa using L40a_m228 hw (by decide:1≤999)
  linarith only[h3,h4,L40a_m225 h5 hu.le,(L40a_m40 hn).2.2.2.2.2]
 constructor
 ·intro e
  refine ⟨(L40a_m31 q h hq B e).1,?_⟩
  unfold p L40a_m218
  split
  ·linarith only[add_one_le_exp (-q),hq1]
  exact (div_le_iff₀ ht).mpr (by linarith only[he,h1,h₂])
 intro e he'
 unfold p L40a_m218
 rw[if_neg (by omega:e.card≠B)]
 exact (le_div_iff₀ ht).mpr (by linarith only[he,h1,h₂])
lemma L40a_m142
  (R:Block n) (q:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x))
  (D:ℝ) (hd:D - (q*A*nu n A+(q*nu R.card (A-1)*d (A-1))^2/(2*d n))≤ eps n/3200):
  let W:=powN n (1/1000000)
  4*D*(W^100*powN n (-1/250))≤ eps n/800:=by
 intro W
 let u:=powN n (-1/250)
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw1:=L40a_m215 hw
 have hw0:=L40a_m214 hw
 have hu:0< u:=(L40a_m86 hn hs q hq hq').1
 have h1:=(L40a_m134 hn hs R q hq hq').1
 have h₂:D≤4*W^6:=by
  change q*A*nu n A+(q*nu R.card (A-1)*d (A-1))^2/(2*d n)≤3*W^6 at h1
  linarith only[hd,h1,(L40a_m40 hn).2.2.2.2.2,one_le_pow₀ (n:=6) hw1]
 have h3:16*W^106≤W^999:=L40a_m250 hw (by norm_num) (by decide)
 have h4:W^999*u≤ eps n/800:=(L40a_m86 hn hs q hq hq').2.2.2.2.2.1
 change 4*D*(W^100*u)≤_
 linarith only[h4,L40a_m225 h₂ (by positivity:0≤W^100*u),
  L40a_m225 h3 hu.le]
lemma L40a_m144 (avd:NoHits)
  (u:ThinSetup n A k H j r)
  (counts:∀q h:ℝ,0≤ q→ q≤(L n)^10*powN n (-x)→|h|≤(L n)^10/n→
  let C:=(sparseTrial A k H j r).C
  ∀i∈C,∀Q:Fam n,(Q=∅∨∃v∈C,v.2=Q)→
  let P:=i.2
  let B:=A-1
  let R:=leftV H
  let _V:=nu R.card B
  let F:=inside (H∪(P∪Q))
  let lpart:=L40a_m220 B P Q
  let rpart:=L40a_m233 B P Q
  let T:=L40a_m222 A B H (P∪Q) R
  let E0:=L40a_m219 B F
  let K:=L40a_m221 A T F (lpart∪rpart) E0
  let p:=L40a_m218 n B q h
  let X:=L40a_m223 A R F
  let Y:=L40a_m223 B R F
  let contained:=fun U V=>U∈X∧V∈Y∧V⊆U
  let share:=fun U V=>U∈Y∧V∈Y∧(pairs V∩pairs U).card=1
  let S:=fun U V=> contained U V∨contained V U∨share U V
  let Reg:=fun U=>(pairs U∩F).card≤1
  let G:=fun U V=>U≠V∧¬Disjoint (E0 U) (E0 V)∧¬S U V∧
   (¬Reg U∨(Reg V∧(U.card=A∨
    (V.card=B∧(U∉Y∨(pairs V∩pairs U).card≠1)))))
  let W:=powN n (1/1000000)
  let η:=powN n (-1/250)
  let row:=fun U=>∑V∈K with G U V,allOn p (E0 V\E0 U)
  let third:=fun U V=>
   let X:=E0 U∪E0 V
   ∑T∈K with T≠U∧T≠V∧¬Disjoint (E0 T) X,allOn p (E0 T\X)
  (Q=∅→(∑U∈T\K,allOn p (E0 U))≤ eps n/800)∧
  (∑U∈K,allOn p (E0 U)*row U)≤ eps n/1600∧
  ∀U V,S U V→ third U V≤W^100*η):
  PlantedPhi A x H k j r:=by
 apply L40a_m75 hn hs avd u
 intro q h hq hq' hh C i hi Q hQ P B R V F f lpart rpart b T E0 K p S0 D0 δ
 obtain ⟨ho,hrow,ht⟩:=counts q h hq hq' hh i hi Q hQ
 refine ⟨ho,?_⟩
 intro m z hz him E J cov
 obtain ⟨hp,hp2,hpd,_⟩:=L40a_m45 u i.2 (Or.inr ⟨i,hi,rfl⟩)
 obtain ⟨hqcard,hq2,hqd,_⟩:=L40a_m45 u Q hQ
 have hS:|(∑U∈K,allOn p (E0 U))-S0|≤ eps n/800:=
  L40a_m113 hn hs H P Q u.ht.1 hp hqcard hpd hqd hp2 hq2 q h hq hq' hh
 rw[←him,sum_image hz.injOn] at hS
 refine ⟨hS,?_⟩
 let X:=L40a_m223 A R F
 let Y:=L40a_m223 B R F
 let contained:=fun U V=>U∈X∧V∈Y∧V⊆U
 let share:=fun U V=>U∈Y∧V∈Y∧(pairs V∩pairs U).card=1
 let S:=fun U V=> contained U V∨contained V U∨share U V
 let D:=J.filter (fun ij=>S (z ij.1) (z ij.2))
 let joint:=fun ij:Fin m×Fin m=> allOn p (E ij.1∪E ij.2)
 have hD:D⊆J:=fsb _ _
 have ha:|(∑ij∈D,cov ij)-D0|≤ eps n/3200:=
  L40a_m136 hn hs H P Q u.ht.1 hp hqcard hpd hqd hp2 hq2 q h hq hq' hh m z hz him
 have he:=(L40a_m40 hn).2.2.2.2.1
 obtain ⟨ha0,ha1⟩:=abs_le.mp ha
 let Reg:=fun U=>(pairs U∩F).card≤1
 let G:=fun U V=>U≠V∧¬Disjoint (E0 U) (E0 V)∧¬S U V∧
  (¬Reg U∨(Reg V∧(U.card=A∨
   (V.card=B∧(U∉Y∨(pairs V∩pairs U).card≠1)))))
 let W:=powN n (1/1000000)
 let η:=powN n (-1/250)
 let row:=fun U=>∑V∈K with G U V,allOn p (E0 V\E0 U)
 have hprob:=(L40a_m140 hn hs q h hq hq' hh).1
 have hU (U:Block n) (hu:U∈K):U.card=A∨U.card=B:=L40a_m224 (mf.mp hu).1
 have h0 (U):¬G U U:=fun h'=> h'.1 rfl
 have h1 (U) (hu:U∈K) (V) (hv:V∈K) (hne:U≠V)
   (had:¬Disjoint (E0 U) (E0 V)) (h:¬S U V):G U V∨G V U:=by
  have h':¬S V U:=by
   rintro (h1 | h1 | ⟨hv,hu,he⟩)
   ·exact h (Or.inr (Or.inl h1))
   ·exact h (Or.inl h1)
   exact h (Or.inr (Or.inr ⟨hu,hv,(congrArg Finset.card (Finset.inter_comm _ _)).trans he⟩))
  have had':¬Disjoint (E0 V) (E0 U):=fun h=> had h.symm
  by_cases ha:Reg U
  ·by_cases hb:Reg V
   ·rcases hU U hu with hc | hc
    ·exact Or.inl ⟨hne,had,h,Or.inr ⟨hb,Or.inl hc⟩⟩
    rcases hU V hv with hd | hd
    ·exact Or.inr ⟨hne.symm,had',h',Or.inr ⟨ha,Or.inl hd⟩⟩
    by_cases hy:U∈Y
    ·by_cases hy':V∈Y
     ·have hes:(pairs V∩pairs U).card≠1:=
       fun he=> h (Or.inr (Or.inr ⟨hy,hy',he⟩))
      exact Or.inl ⟨hne,had,h,Or.inr ⟨hb,Or.inr ⟨hd,Or.inr hes⟩⟩⟩
     exact Or.inr ⟨hne.symm,had',h',Or.inr ⟨ha,Or.inr ⟨hc,Or.inl hy'⟩⟩⟩
    exact Or.inl ⟨hne,had,h,Or.inr ⟨hb,Or.inr ⟨hd,Or.inl hy⟩⟩⟩
   exact Or.inr ⟨hne.symm,had',h',Or.inl hb⟩
  exact Or.inl ⟨hne,had,h,Or.inl ha⟩
 have hrem:(∑ij∈J\D,joint ij)≤ eps n/1600:=
  (L40a_m143 K E0 p (fun e=>(hprob e).1) S G h0 h1 z hz him).trans hrow
 have h1:(∑ij∈J\D,cov ij)≤∑ij∈J\D,joint ij:=by
  apply sls
  intro ij _
  have hw (U:Fam n):0≤ allOn p U:=
   prod_nonneg fun e _=>(L40a_m31 q h hq B e).1
  exact sub_le_self _ (mul_nonneg (hw _) (hw _))
 refine ⟨?_,D,hD,?_,?_⟩
 ·rw[←sum_sdiff hD]
  unfold δ
  linarith only[ha1,he,hrem,h1]
 ·unfold δ
  linarith only[ha0,he]
 have hd (ij) (hij:ij∈D):¬Disjoint (E0 (z ij.1)) (E0 (z ij.2)):=
  (mf.mp (mf.mp hij).1).2.2
 have hw:0≤W^100*η:=by unfold W η powN; positivity
 refine (L40a_m141 K E0 p hprob z hz him D (W^100*η) hw hd
  (fun ij hij=> ht _ _ (mf.mp hij).2)).trans ?_
 exact L40a_m142 hn hs R q hq hq' _ ha1
lemma L40a_m146
  (R:Block n) (q:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x)):
  let W:=powN n (1/1000000)
  let η:=powN n (-1/250)
  let V:=nu R.card (A-1)
  4*nu n A*(W^60/n+W^4*η*(W*q))+
   4*q*V*(W^60*η/n+W^3/n*(W^60/n))+2*W*(W^60*η)≤ eps n/1600:=by
 intro W η V
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw1:=L40a_m215 hw
 have hw0:=L40a_m214 hw
 have hn0:=zero_lt_one.trans (L40a_m40 hn).1
 have hr:R.card≤ n:=by simpa using clc (subset_univ R)
 obtain ⟨_,_,_,ha,hb⟩:=L40a_m54 hn hs R.card hr q hq hq'
 obtain ⟨hη,hη1,hμ,_,_,hε,_⟩:=L40a_m86 hn hs q hq hq'
 change 0<η at hη
 change 1≤η*n at hη1
 change nu n A≤η*n at hμ
 change q*nu n A≤W at ha
 change q*V≤W^2*n at hb
 have h1:4*nu n A*(W^60/n+W^4*η*(W*q))≤(4*W^60+4*W^6)*η:=by
  have he:4*nu n A*(W^60/n+W^4*η*(W*q))=
    4*nu n A*(W^60/n)+4*(q*nu n A)*(W^5*η):=by ring
  rw[he]
  calc
   _≤4*(η*n)*(W^60/n)+4*W*(W^5*η):=by gcongr
   _=_:=by field_simp
 have h₂:4*q*V*(W^60*η/n+W^3/n*(W^60/n))≤(4*W^62+4*W^65)*η:=by
  rw[mul_assoc 4]
  calc
   _≤4*(W^2*n)*(W^60*η/n+W^3/n*(W^60/n)):=by gcongr
   _=4*W^62*η+4*W^65*(1/(n:ℝ)):=by field_simp
   _≤4*W^62*η+4*W^65*η:=by
    have hh:1/(n:ℝ)≤η:=(div_le_iff₀ hn0).mpr hη1
    gcongr
   _=_:=by ring
 have h3:36*W^65≤W^999:=L40a_m250 hw (by norm_num) (by decide)
 have h4 (k:ℕ) (hk:k≤65):=
  L40a_m225 (L40a_m228 hw1 hk) hη.le
 change W^999*η≤ eps n/800 at hε
 linarith only[h1,h₂,h4 60 (by decide),h4 6 (by decide),h4 62 (by decide),
  h4 61 (by decide),L40a_m225 h3 hη.le,hε]
lemma L40a_m148
  (H P Q:Fam n) (hH:regular n A H)
  (hp:P.card≤ n) (hq:Q.card≤ n) (hp1:disj P) (hq1:disj Q)
  (hp2:∀U∈P,U.card≤A-1) (hq2:∀U∈Q,U.card≤A-1)
  (q h:ℝ) (hq0:0≤ q) (hq':q≤(L n)^10*powN n (-x))
  (hh:|h|≤(L n)^10/n) (row:Block n→ℝ):
  let B:=A-1
  let R:=leftV H
  let _V:=nu R.card B
  let F:=inside (H∪(P∪Q))
  let lpart:=L40a_m220 B P Q
  let rpart:=L40a_m233 B P Q
  let T:=L40a_m222 A B H (P∪Q) R
  let E0:=L40a_m219 B F
  let K:=L40a_m221 A T F (lpart∪rpart) E0
  let p:=L40a_m218 n B q h
  let X:=L40a_m223 A R F
  let Y:=L40a_m223 B R F
  let W:=powN n (1/1000000)
  let η:=powN n (-1/250)
  (∀U∈K,(pairs U∩F).card≤1→U.card=A→
   row U≤W^60/n+(if U∈X then 0 else W*q))→
  (∀U∈K,(pairs U∩F).card≤1→U.card=B→
   row U≤W^60*η/n+(if U∈Y then 0 else W^60/n))→
  (∀U∈K,¬(pairs U∩F).card≤1→ row U≤W^60*η)→
  (∑U∈K,allOn p (E0 U)*row U)≤ eps n/1600:=by
 intro B R V F lpart rpart T E0 K p X Y W η ha hb hz
 let D:=lpart∪rpart
 let Z:=((univ:Block n).powersetCard A).filter
  (fun V=>∃U∈D,U⊆V∧pairs V∩F=pairs U)
 let X0:=((univ:Block n).powersetCard A).filter
  (fun U=>(pairs U∩F).card≤1)
 let Y0:=(R.powersetCard B).filter (fun U=>(pairs U∩F).card≤1)
 let w:=fun U=> allOn p (E0 U)
 have hA:=(L40a_m41 hn hs).1
 have hB:=L40a_m238 hA
 have hAB:A=B+1:=L40a_m216 hA
 have hF:F⊆pairs univ:=L40a_m22 _
 obtain ⟨hD,hD',hD3⟩:=L40a_m111 H P Q B hB hp hq
 have hD2 (U) (hu:U∈D):U.card=B:=(hD3 U hu).1
 obtain ⟨hZ,hk⟩:=L40a_m107 (P∪Q) H D A B hAB hB R hD2
 change K=X0∪Y0∪Z∧Disjoint X0 Y0∧Disjoint (X0∪Y0) Z at hk
 obtain ⟨hn',hw,hwA,hAsq,hm,hm',hc,hd⟩:=L40a_m96 hn hs H P Q hH hp hq hp1 hq1 hp2 hq2
 change 1000≤W at hw
 change (A:ℝ)≤W at hwA
 have hw0:=L40a_m212 hw
 have hn0:=L40a_m211 hn'
 have hB1:(B:ℝ)≤W:=(Nat.cast_le.mpr (Nat.sub_le A 1)).trans hwA
 have hA2:d A≤W:=
  (show d A≤(A:ℝ)^2 by unfold d; exact_mod_cast Nat.choose_le_pow A 2).trans hAsq
 have hB2:d B≤W:=
  (Nat.cast_le.mpr (Nat.choose_le_choose 2 (Nat.sub_le A 1))).trans hA2
 obtain ⟨hη,hη1,hμ,_⟩:=L40a_m86 hn hs q hq0 hq'
 change 0<η at hη
 have hm₀:(n:ℝ)-R.card≤2*(η*n)*W:=hm'.trans
  (L40a_m225 (L40a_m226 hμ L40a_m229) hw0.le)
 have hw1 (U):0≤ w U:=prod_nonneg (fun e _=>(L40a_m31 q h hq0 B e).1)
 have hf (U) (h:Disjoint (pairs U) F):(pairs U∩F).card≤1:=by
  rw[disjoint_iff_inter_eq_empty.mp h]; simp
 have hX:X⊆X0:=by
  intro U hu
  obtain ⟨h1,h₂⟩:=mf.mp hu
  exact mf.mpr ⟨mc.mpr
   ⟨subset_univ _,(mc.mp h1).2⟩,hf U h₂⟩
 have hY:Y⊆Y0:=by
  intro U hu
  obtain ⟨h1,h₂⟩:=mf.mp hu
  exact mf.mpr ⟨h1,hf U h₂⟩
 have hX0:X0.card≤ n.choose A:=by
  simpa [cpc] using clc
   (show X0⊆(univ:Block n).powersetCard A from fsb _ _)
 have hY0:Y0.card≤R.card.choose B:=by
  simpa [cpc] using clc
   (show Y0⊆R.powersetCard B from fsb _ _)
 have hx':=(L40a_m118 R F A hF (L40a_m248 hA) hn' W η hw hη1 hm₀ hwA hA2 hc).2
 have hy':=L40a_m147 R F B hB hn' hm W hw hB2 hB1 hc
 have h1:(∑U∈X0,w U*row U)≤4*nu n A*(W^60/n+W^4*η*(W*q)):=by
  refine le_trans (L40a_m145 X0 X _ hX0 hX w row (4*(2:ℝ)^(-d A))
   (W^60/n) (W*q) (W^4*η) (by positivity) (by positivity) (by positivity) ?_ hx' ?_) ?_
  ·intro U hu
   have hu':=(mc.mp (mf.mp hu).1).2
   have he:=L40a_m69 hn hs q h hq0 hh U F hu'.le (mf.mp hu).2
   change w U≤4*(if U.card=B then q else 1)*(2:ℝ)^(-d U.card) at he
   rw[hu',if_neg (L40a_m217 hA),mul_one] at he
   exact ⟨hw1 _,he⟩
  ·intro U hu
   exact ha U (by rw[hk.1]; exact mu.mpr (Or.inl (mu.mpr (Or.inl hu)))) (mf.mp hu).2
    (mc.mp (mf.mp hu).1).2
  exact le_of_eq (by unfold nu; ring)
 have h₂:(∑U∈Y0,w U*row U)≤4*q*V*(W^60*η/n+W^3/n*(W^60/n)):=by
  refine le_trans (L40a_m145 Y0 Y _ hY0 hY w row (4*q*(2:ℝ)^(-d B))
   (W^60*η/n) (W^60/n) (W^3/n) (by positivity) (by positivity) (by positivity) ?_ hy' ?_) ?_
  ·intro U hu
   have hu':=(mc.mp (mf.mp hu).1).2
   have he:=L40a_m69 hn hs q h hq0 hh U F (hu'.le.trans (Nat.sub_le A 1)) (mf.mp hu).2
   change w U≤4*(if U.card=B then q else 1)*(2:ℝ)^(-d U.card) at he
   rw[hu',if_pos rfl] at he
   exact ⟨hw1 _,he⟩
  ·intro U hu
   exact hb U (by rw[hk.1]; exact mu.mpr (Or.inl (mu.mpr (Or.inr hu)))) (mf.mp hu).2
    (mc.mp (mf.mp hu).1).2
  exact le_of_eq (by unfold V nu; ring)
 have h3:(∑U∈Z,w U*row U)≤2*W*(W^60*η):=by
  have hD0:(D.card:ℝ)≤2*n:=by
   have hx:(D.card:ℝ)≤(n:ℝ)+n:=mod_cast hD
   linarith only[hx]
  have hZ':(Z.card:ℝ)≤D.card*(n:ℝ):=by
   unfold Z
   rw[hAB]
   exact (L40a_m102 D F B hB hD3 W (L40a_m213 hw) hB1 hd).1
  have h4:(∑U∈Z,w U*row U)≤∑_U∈Z,(W/(n:ℝ)^2)*(W^60*η):=by
   apply sls
   intro U hu
   obtain ⟨ha,W',hw',he⟩:=hZ U hu
   have hb:=hD2 W' hw'
   have hf':¬(pairs U∩F).card≤1:=by
    rw[he,pairs,cpc,hb]
    have ht:=Nat.choose_le_choose 2 hB
    exact not_le_of_gt (lt_of_lt_of_le (by decide:1<Nat.choose 4 2) ht)
   have hz':=hz U (by rw[hk.1]; exact mu.mpr (Or.inr hu)) hf'
   have h5:=L40a_m57 F U B hB ((Nat.sub_le A 1).trans ha.ge) (Or.inr ⟨ha.trans hAB,W',hb,he⟩)
   obtain ⟨hh0,hh1,_⟩:=L40a_m60 hn hs h hh
   have h6:w U≤W/(n:ℝ)^2:=
    (L40a_m58 B hB F U q h hh0 hh1 h5).trans (L40a_m59 hn hs)
   exact (L40a_m226 hz' (hw1 U)).trans
    (L40a_m225 h6 (by positivity))
  rw[sum_const,nsmul_eq_mul] at h4
  have h5:=hZ'.trans (L40a_m225 hD0 hn0.le)
  exact h4.trans ((L40a_m225 h5 (by positivity)).trans
   (le_of_eq (by field_simp)))
 rw[hk.1,sum_union hk.2.2,sum_union hk.2.1]
 exact (add_le_add (add_le_add h1 h₂) h3).trans (L40a_m146 hn hs R q hq0 hq')
lemma L40a_m155
  (i l t:ℕ) (hi:(3/2)*L n≤(i:ℝ))
  (hl:A-1≤ i+l) (ht:t≤2) (ht':t≤ l):
  let W:=powN n (1/1000000)
  (W^2)^l*(n:ℝ)^(l+t)≤W^16*((2:ℝ)^i)^l:=by
 intro W
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw1:=L40a_m215 hw
 have hw0:=L40a_m214 hw
 have hn0:=zero_lt_one.trans (L40a_m40 hn).1
 have h0:=L40a_m231
 by_cases h:l≤4
 ·have h1:(n:ℝ)^2≤W*pwr (A-1):=by
   have hh:2/pwr (A-1)≤W/(n:ℝ)^2:=L40a_m59 hn hs
   rw[div_le_div_iff₀ (by unfold pwr; positivity) (by positivity)] at hh
   linarith only[hh,sq_nonneg (n:ℝ)]
  have h₂:(n:ℝ)^2≤W^2*(2:ℝ)^i:=by
   have he:(2:ℝ)^l≤W:=
    (L40a_m228 L40a_m230 h).trans (by linarith only[hw])
   refine (h1.trans (L40a_m226
    (L40a_m228 L40a_m230 hl) hw0.le)).trans ?_
   rw[pow_add,sq,mul_assoc W W]
   apply L40a_m226 _ hw0.le
   rw[mul_comm W]
   exact L40a_m226 he (by positivity)
  have h3:(n:ℝ)^(l+t)≤(W^2*(2:ℝ)^i)^l:=by
   refine le_trans ?_ (pow_le_pow_left₀ (sq_nonneg _) h₂ l)
   rw[←pow_mul]
   exact L40a_m228 (L40a_m40 hn).1.le (by omega)
  refine (L40a_m226 h3 (by positivity)).trans ?_
  rw[mul_pow (W^2) ((2:ℝ)^i),←mul_assoc,←mul_pow,←pow_add,←pow_mul]
  exact L40a_m225 (L40a_m228 hw1 (by omega)) (by positivity)
 have hl':(5:ℝ)≤ l:=by exact_mod_cast (show 5≤ l by omega)
 have ht1:(t:ℝ)≤2:=mod_cast ht
 have hL:0≤L n:=(L40a_m214 (L40a_m40 hn).2.1).le
 obtain ⟨_,he,hW⟩:=L40a_m150 hn
 change W=_ at hW
 refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hw1))
 rw[hW,←he,←pow_mul,←rpow_mul_natCast h0.le,
  ←rpow_mul_natCast h0.le,←pow_mul,←rpow_natCast,←rpow_add h0]
 apply rpow_le_rpow_of_exponent_le L40a_m230
 push_cast
 linarith only[L40a_m226 ht1 hL,L40a_m226 hl' hL,
  L40a_m225 hi (Nat.cast_nonneg (α:=ℝ) l),hL]
lemma L40a_m157
  (D:Block n) (J:Fam n) (s t:ℕ) (ht:t≤2)
  (hs0:A-1≤ s) (hs1:s≤A) (hd:D.card≤A)
  (f:Block n→ℝ) (a:ℝ) (ha:0≤ a)
  (hj:∀U∈J,U.card=s∧t≤(U\D).card∧
   (3/2)*L n≤((U∩D).card:ℝ)∧
   f U*((2:ℝ)^(U∩D).card)^(U\D).card≤4*a*(powN n (1/1000000))^(U\D).card):
  let W:=powN n (1/1000000)
  (∑U∈J,f U)≤W^19*(a/(n:ℝ)^t):=by
 intro W
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw1:=L40a_m215 hw
 have hw0:=L40a_m214 hw
 have hn0:=zero_lt_one.trans (L40a_m40 hn).1
 have hA:(A:ℝ)≤W:=by
  have h1:1≤(A:ℝ):=L40a_m237 (L40a_m41 hn hs).1
  have h₂:(A:ℝ)^2≤W:=(L40a_m53 hn hs).2.2.2.2.1
  nlinarith only[h1,h₂]
 let g:=fun U=>(U\D).card
 have hg (U) (hu:U∈J):g U∈Finset.range (s+1):=by
  have h:g U≤U.card:=clc sdiff_subset
  rw[(hj U hu).1] at h
  exact Finset.mem_range.mpr (by omega)
 have hi (l) (_:l∈Finset.range (s+1)):
   (∑U∈J with g U=l,f U)≤4*W^17*(a/(n:ℝ)^t):=by
  let X:=J.filter (fun U=> g U=l)
  let i:=s-l
  have h1 (U) (hu:U∈X):U.card=s∧(U\D).card=l∧(U∩D).card=i:=by
   obtain ⟨hu,he⟩:=mf.mp hu
   have hc:=(hj U hu).1
   have hh:=card_sdiff_add_card_inter U D
   change (U\D).card=l at he
   unfold i
   omega
  have h₂:=L40a_m156 D X s l (by omega) W hw1 ((Nat.cast_le.mpr hd).trans hA)
   (fun U hu=>⟨(h1 U hu).1,(h1 U hu).2.1⟩)
  have h3 (U) (hu:U∈X):f U*((2:ℝ)^i)^l≤4*a*W^l:=by
   rw[←(h1 U hu).2.1,←(h1 U hu).2.2]
   exact (hj U (mf.mp hu).1).2.2.2
  by_cases hX:X.Nonempty
  ·obtain ⟨U,hu⟩:=hX
   obtain ⟨_,hl,hi,_⟩:=hj U (mf.mp hu).1
   rw[(h1 U hu).2.1] at hl
   rw[(h1 U hu).2.2] at hi
   have h4:(W^2)^l*(n:ℝ)^(l+t)≤W^16*((2:ℝ)^i)^l:=
    L40a_m155 hn hs i l t hi (by unfold i; omega) ht hl
   have h5:=sls h3
   rw[←sum_mul,sum_const,nsmul_eq_mul] at h5
   apply le_of_mul_le_mul_right _ (show 0<((2:ℝ)^i)^l by positivity)
   refine h5.trans ((L40a_m225 h₂ (by positivity:0≤4*a*W^l)).trans ?_)
   rw[pow_add (n:ℝ) l t] at h4
   have hz:=L40a_m226 h4 (by positivity:0≤4*a*W)
   rw[←pow_mul,pow_mul'] at hz
   rw[pow_succ W l,←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
   linarith only[hz]
  have he:X=∅:=by ext U; simp; exact fun h=> hX ⟨U,h⟩
  change (∑U∈X,f U)≤_
  rw[he,sum_empty]
  positivity
 have h:=sls hi
 rw[sum_fiberwise_of_maps_to hg,sum_const,nsmul_eq_mul] at h
 simp at h
 refine h.trans ?_
 rw[←mul_assoc]
 apply L40a_m225 _ (by positivity)
 have h1:((s:ℝ)+1)*4≤W^2:=by
  nlinarith only[hw,(Nat.cast_le.mpr hs1).trans hA]
 linarith only[L40a_m225 h1 (by positivity:0≤W^17)]
lemma L40a_m158
  (q h:ℝ) (hq:0≤ q) (hh:|h|≤(L n)^10/n)
  (s:ℕ) (hs':s≤A) (U:Block n) (hu:U.card=s)
  (F D:Fam n) (hm:s=A-1→U∉D):
  let B:=A-1
  let E:=(pairs U\F)∪(if U.card=B then {U} else ∅)
  let p:=L40a_m218 n B q h
  let a:=if s=B then q else 1
  0≤ allOn p (E\D)∧
  allOn p (E\D)*2^(pairs U\(F∪D)).card≤2*a:=by
 intro B E p a
 let t:=exp h/(exp h+1)
 let β:=1-exp (-q)
 let m:=(pairs U\(F∪D)).card
 have hA:=(L40a_m41 hn hs).1
 have hb:=L40a_m238 hA
 have he:E\D=(pairs U\(F∪D))∪(if U.card=B then {U} else ∅):=by
  ext e
  by_cases hh:U.card=B
  ·have h':U∉D:=hm (hu.symm.trans hh)
   simp only[E,hh,msd,mu]
   by_cases h1:e=U
   ·subst e; simp[h']
   simp[h1]
   tauto
  simp only[E,if_neg hh,Finset.union_empty,msd,mu]
  tauto
 have hc:(m:ℝ)≤ d A:=by
  have ht:=clc (sdiff_subset (s:=pairs U) (t:=F∪D))
  rw[pairs,cpc,hu] at ht
  exact Nat.cast_le.mpr (ht.trans (Nat.choose_le_choose 2 hs'))
 obtain ⟨hh0,_,hh2⟩:=L40a_m60 hn hs h hh
 have ht:(2*t)^m≤2:=(L40a_m39 h hh0 m
  ((L40a_m225 hc (abs_nonneg h)).trans hh2)).2.1
 have hp:allOn p (E\D)=(if s=B then β else 1)*t^m:=by
  rw[he]
  have hx:=L40a_m108 U (F∪D) B hb t β
  dsimp only at hx
  rw[←hu]
  exact hx
 have hβ:(if s=B then β else 1)≤ a:=by
  unfold a β
  split
  ·linarith only[add_one_le_exp (-q)]
  exact le_rfl
 have ha:0≤ a:=by unfold a; split<;> positivity
 refine ⟨prod_nonneg fun e _=>(L40a_m31 q h hq B e).1,?_⟩
 rw[hp,mul_assoc,mul_comm (t^m),←mul_pow,mul_comm 2 a]
 exact mul_le_mul hβ ht (pow_nonneg (by unfold t; positivity) _) ha
lemma L40a_m166
  (q h:ℝ) (hq:0≤ q) (hh:|h|≤(L n)^10/n)
  (U V:Block n) (hu:U.card≤A) (hv:V.card≤A) (huv:(U∩V).card≤2)
  (F D J:Fam n) (hd:∀e∈D,e.card=2→ e∈pairs U∪pairs V)
  (s k:ℕ) (hs0:A-1≤ s) (hs1:s≤A) (hk:k≤3)
  (hj:∀Z∈J,Z.card=s∧(pairs Z∩F).card≤1∧(s=A-1→Z∉D)∧
   k≤(Z∩(U∪V)).card∧¬Z⊆U∧¬Z⊆V):
  let B:=A-1
  let E:=L40a_m219 B F
  let p:=L40a_m218 n B q h
  let W:=powN n (1/1000000)
  let a:=if s=B then q else 1
  (∑Z∈J,allOn p (E Z\D))≤W^15*(a*nu n s/(n:ℝ)^k)+2*W^19*(a/n):=by
 intro B E p W a
 let f:=fun Z=> allOn p (E Z\D)
 let near:=fun X Z:Block n=>(3/2)*L n≤((Z∩X).card:ℝ)
 let J1:=J.filter (fun Z=>¬near U Z)
 let J2:=J1.filter (fun Z=>¬near V Z)
 have hw:10000≤W:=(L40a_m42 hn).1
 have ha:0≤ a:=by unfold a; split<;> positivity
 have hA:(A:ℝ)≤W:=by
  have h1:1≤(A:ℝ):=L40a_m237 (L40a_m41 hn hs).1
  have h₂:(A:ℝ)^2≤W:=(L40a_m53 hn hs).2.2.2.2.1
  nlinarith only[h1,h₂]
 have hf (Z) (hz:Z∈J):
   0≤ f Z∧f Z*2^(pairs Z\(F∪D)).card≤2*a:=
  L40a_m158 hn hs q h hq hh s hs1 Z (hj _ hz).1 F D (hj _ hz).2.2.1
 have h0 (X Y:Block n) (L':Fam n) (hL:L'⊆J) (hx:X.card≤A)
   (hy:(X∩Y).card≤2)
   (hne:∀Z∈J,¬Z⊆X)
   (he:∀e∈D,e.card=2→ e∈pairs X∪pairs Y):
   (∑Z∈L' with near X Z,f Z)≤W^19*(a/n):=by
  have h':(∑Z∈L' with near X Z,f Z)≤W^19*(a/(n:ℝ)^1):=by
   apply L40a_m157 hn hs X _ s 1 (by decide) hs0 hs1 hx f a ha
   intro Z hz
   obtain ⟨hz,hzx⟩:=mf.mp hz
   have h:=hL hz
   have hn':(Z\X).Nonempty:=by
    have ht:=hne Z h
    rw[Finset.subset_iff] at ht
    push Not at ht
    obtain ⟨z,hz,hz'⟩:=ht
    exact ⟨z,msd.mpr ⟨hz,hz'⟩⟩
   exact ⟨(hj Z h).1,card_pos.mpr hn',hzx,
    L40a_m160 hn _ _ _ (L40a_m164 Z X Y F D hy (hj Z h).2.1 he) _
     a (hf Z h).1 ha (hf Z h).2⟩
  rwa [pow_one] at h'
 have hn1:=h0 U V J (fun _ h=> h) hu huv (fun Z hz=>(hj Z hz).2.2.2.2.1) hd
 have hn2:=h0 V U J1 (fsb _ _) hv (by rw[Finset.inter_comm]; exact huv)
  (fun Z hz=>(hj Z hz).2.2.2.2.2) (by rw[Finset.union_comm (pairs V)]; exact hd)
 have hN (C:Block n) (_:C.card≤ s):((U∪V).card:ℝ)≤W^2:=by
  have h:(U∪V).card≤A+A:=(card_union_le _ _).trans (by omega)
  have h':((U∪V).card:ℝ)≤(A:ℝ)+A:=mod_cast h
  nlinarith only[h',hA,hw]
 have h₂:(∑Z∈J2,f Z)≤W^15*(a*nu n s/(n:ℝ)^k):=by
  apply L40a_m154 hn J2 s k hk
   ((Nat.cast_le.mpr hs1).trans (L40a_m53 hn hs).2.2.2.1)
   ((Nat.cast_le.mpr hs1).trans hA) f a ha (fun _=>U∪V) hN
  intro Z hz
  obtain ⟨hz,hv⟩:=mf.mp hz
  obtain ⟨hz,hu⟩:=mf.mp hz
  obtain ⟨hzs,hzf,_,hz1,_⟩:=hj Z hz
  have he:Z\(Z\(U∪V))=Z∩(U∪V):=by
   ext
   simp only[msd,mi]
   tauto
  refine ⟨hzs,Z\(U∪V),sdiff_subset,by rw[he]; exact inter_subset_right,
   by rw[he]; exact hz1,(pairs Z∩(F∪D)).card,?_,?_⟩
  ·have hc:=card_sdiff_add_card_inter (pairs Z) (F∪D)
   rw[show (pairs Z).card=s.choose 2 by rw[pairs,cpc,hzs]] at hc
   exact L40a_m159 _ _ _ hc.symm.le _ _ (hf Z hz).1 ha (hf Z hz).2
  rw[he]
  obtain ⟨h1,h₂⟩:=L40a_m162 Z U V F D hzf hd
  exact L40a_m165 hn _ _ _ _ h1 h₂ (le_of_not_ge hu) (le_of_not_ge hv)
   (L40a_m163 Z U V huv)
 change (∑Z∈J,f Z)≤_
 have he:(∑Z∈J,f Z)=(∑Z∈J with near U Z,f Z)+
   ((∑Z∈J1 with near V Z,f Z)+∑Z∈J2,f Z):=by
  rw[←sfaf J (near U) f]
  exact congrArg _ (sfaf J1 (near V) f).symm
 rw[he]
 linarith only[hn1,hn2,h₂]
lemma L40a_m167
  (q:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x)):
  let B:=A-1
  let W:=powN n (1/1000000)
  let η:=powN n (-1/250)
  let b:=fun s k (a:ℝ)=>W^15*(a*nu n s/(n:ℝ)^(k:ℕ))+2*W^19*(a/n)
  b A 2 1+b B 2 q≤W^25/n∧b B 2 q≤W^25/n∧b B 3 q≤W^25*η/n:=by
 intro B W η b
 obtain ⟨_,hV,_,_,hV'⟩:=L40a_m54 hn hs n le_rfl q hq hq'
 obtain ⟨hη,hη1,_,hq1,_,_,hq2⟩:=L40a_m86 hn hs q hq hq'
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw1:=L40a_m215 hw
 have hw0:=L40a_m214 hw
 have hn0:=zero_lt_one.trans (L40a_m40 hn).1
 change 0<η at hη
 change 1≤η*n at hη1
 change q≤W*η at hq1
 change W*η≤1 at hq2
 change q*nu n B≤W^2*n at hV'
 have h1:b A 2 1≤(W^15+2*W^19)/n:=by
  unfold b
  have h:=(L40a_m41 hn hs).2.2
  calc
   _≤W^15*(1*(n:ℝ)/(n:ℝ)^2)+2*W^19*(1/n):=by gcongr
   _=_:=by field_simp
 have h₂:b B 2 q≤(W^17+2*W^19)/n:=by
  unfold b
  have h:=hq1.trans hq2
  calc
   _≤W^15*(W^2*n/(n:ℝ)^2)+2*W^19*(1/n):=by gcongr
   _=_:=by field_simp
 have h3:b B 3 q≤(W^17+2*W^20)*η/n:=by
  unfold b
  have h:q*nu n B≤W^2*n*(η*n):=
   hV'.trans (le_mul_of_one_le_right (by positivity) hη1)
  calc
   _≤W^15*(W^2*n*(η*n)/(n:ℝ)^3)+2*W^19*(W*η/n):=by gcongr
   _=_:=by field_simp
 have hx:6*W^20≤W^25:=L40a_m250 hw (by norm_num) (by decide)
 have hy (l:ℕ) (hl:l≤20):=L40a_m228 hw1 hl
 refine ⟨(add_le_add h1 h₂).trans ?_,h₂.trans ?_,h3.trans ?_⟩
 ·rw[←add_div]
  exact L40a_m227
   (by linarith only[hx,hy 15 (by decide),hy 17 (by decide),hy 19 (by decide)]) hn0.le
 ·exact L40a_m227
   (by linarith only[hx,hy 17 (by decide),hy 19 (by decide),show 0≤W^20 by positivity]) hn0.le
 exact L40a_m227 (L40a_m225
  (by linarith only[hx,hy 17 (by decide),show 0≤W^20 by positivity]) hη.le) hn0.le
lemma L40a_m170
  (q h:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x)) (hh:|h|≤(L n)^10/n)
  (U V:Block n) (hu:U.card≤A) (hv:V.card≤A) (huv:(U∩V).card≤2)
  (F D J:Fam n) (hd:∀e∈D,e.card=2→ e∈pairs U∪pairs V)
  (hj:∀Z∈J,(Z.card=A∨Z.card=A-1)∧(pairs Z∩F).card≤1∧
   (Z.card=A-1→Z∉D)∧2≤(Z∩(U∪V)).card∧¬Z⊆U∧¬Z⊆V):
  let B:=A-1
  let E:=L40a_m219 B F
  let p:=L40a_m218 n B q h
  let W:=powN n (1/1000000)
  (∑Z∈J,allOn p (E Z\D))≤W^25/n:=by
 intro B E p W
 let f:=fun Z=> allOn p (E Z\D)
 let b:=fun s (a:ℝ)=>W^15*(a*nu n s/(n:ℝ)^2)+2*W^19*(a/n)
 have hA:=(L40a_m41 hn hs).1
 have h1:=L40a_m217 hA
 have h₂:B≤A:=Nat.sub_le _ _
 have ht (X:Fam n) (hX:X⊆J) (s:ℕ) (hs0:B≤ s) (hs':s≤A)
   (hx:∀Z∈X,Z.card=s):
   (∑Z∈X,f Z)≤ b s (if s=B then q else 1):=by
  apply L40a_m166 hn hs q h hq hh U V hu hv huv F D X hd s 2 hs0 hs' (by decide)
  intro Z hz
  obtain ⟨_,hf,hm,hi⟩:=hj Z (hX hz)
  exact ⟨hx Z hz,hf,fun h=> hm ((hx Z hz).trans h),hi⟩
 let g:=fun Z:Block n=>Z.card=A
 have h3:=ht (J.filter g) (fsb _ _) A h₂ le_rfl
  (fun Z hz=>(mf.mp hz).2)
 have h4:=ht (J.filter (fun Z=>¬g Z)) (fsb _ _) B le_rfl h₂
  (fun Z hz=>((hj Z (mf.mp hz).1).1.resolve_left (mf.mp hz).2))
 rw[if_neg h1] at h3
 rw[if_pos rfl] at h4
 rw[←sfaf J g]
 exact (add_le_add h3 h4).trans (L40a_m167 hn hs q hq hq').1
lemma L40a_m171
  (q h:ℝ) (hq:0≤ q) (U:Block n) (hu:U.card=A)
  (F D J:Fam n)
  (hj:∀Z∈J,(Z.card=A∨Z.card=A-1)∧Z⊆U∧Z≠U∧(Z.card=A-1→Z∉D)):
  let B:=A-1
  let E:=L40a_m219 B F
  let p:=L40a_m218 n B q h
  let W:=powN n (1/1000000)
  (∑Z∈J,allOn p (E Z\D))≤W*q:=by
 intro B E p W
 have hA:=(L40a_m41 hn hs).1
 have hW:(A:ℝ)≤W:=by
  have h1:1≤(A:ℝ):=L40a_m237 hA
  have h₂:(A:ℝ)^2≤W:=(L40a_m53 hn hs).2.2.2.2.1
  nlinarith only[h1,h₂]
 have hh (Z) (hz:Z∈J):Z.card=B:=by
  obtain ⟨h,hz,hne,_⟩:=hj Z hz
  exact h.resolve_left (fun h=> hne (esc hz
   (hu.le.trans h.symm.le)))
 have hJ:J⊆U.powersetCard B:=fun Z hz=>
  mc.mpr ⟨(hj Z hz).2.1,hh Z hz⟩
 have hc:J.card≤A:=by
  have h1:=clc hJ
  rw[cpc,hu,L40a_m216 hA,
   Nat.choose_succ_self_right] at h1
  exact h1.trans (L40a_m216 hA).ge
 have hw (Z) (hz:Z∈J):allOn p (E Z\D)≤ q:=by
  have hm:Z∈E Z\D:=msd.mpr ⟨mu.mpr
   (Or.inr (by rw[if_pos (hh Z hz)]; simp)),(hj Z hz).2.2.2 (hh Z hz)⟩
  unfold allOn
  rw[←mul_prod_erase _ p hm]
  have hp (e):0≤ p e∧p e<1:=L40a_m31 q h hq B e
  refine (mul_le_of_le_one_right (hp Z).1 (prod_le_one
   (fun e _=>(hp e).1) (fun e _=>(hp e).2.le))).trans ?_
  unfold p L40a_m218
  rw[if_pos (hh Z hz)]
  linarith only[add_one_le_exp (-q)]
 have ht:=sls hw
 rw[sum_const,nsmul_eq_mul] at ht
 exact ht.trans (L40a_m225 ((Nat.cast_le.mpr hc).trans hW) hq)
lemma L40a_m172
  (q h:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x)) (hh:|h|≤(L n)^10/n)
  (U:Block n) (hu:U.card=A) (F D J:Fam n) (hd:∀e∈D,e.card=2→ e∈pairs U)
  (c:Prop) [Decidable c]
  (hj:∀Z∈J,(Z.card=A∨Z.card=A-1)∧(pairs Z∩F).card≤1∧
   (Z.card=A-1→Z∉D)∧2≤(Z∩U).card∧Z≠U∧(c→¬Z⊆U)):
  let B:=A-1
  let E:=L40a_m219 B F
  let p:=L40a_m218 n B q h
  let W:=powN n (1/1000000)
  (∑Z∈J,allOn p (E Z\D))≤W^25/n+(if c then 0 else W*q):=by
 intro B E p W
 let g:=fun Z:Block n=>¬Z⊆U
 let f:=fun Z=> allOn p (E Z\D)
 have h1:(∑Z∈J with g Z,f Z)≤W^25/n:=by
  apply L40a_m170 hn hs q h hq hq' hh U ∅ hu.le (by simp) (by simp)
   F D _ (fun e he hc=> mu.mpr (Or.inl (hd e he hc)))
  intro Z hz
  obtain ⟨hz,h⟩:=mf.mp hz
  obtain ⟨hc,hf,hm,hi,_⟩:=hj Z hz
  rw[Finset.union_empty]
  exact ⟨hc,hf,hm,hi,h,fun h'=> h (h'.trans (Finset.empty_subset _))⟩
 have h₂:(∑Z∈J with ¬g Z,f Z)≤ if c then 0 else W*q:=by
  by_cases hc:c
  ·rw[if_pos hc]
   refine le_of_eq (sum_eq_zero ?_)
   intro Z hz
   obtain ⟨hz,h⟩:=mf.mp hz
   exact (h ((hj Z hz).2.2.2.2.2 hc)).elim
  rw[if_neg hc]
  apply L40a_m171 hn hs q h hq U hu F D
  intro Z hz
  obtain ⟨hz,h⟩:=mf.mp hz
  obtain ⟨hc,_,hm,_,hne,_⟩:=hj Z hz
  exact ⟨hc,by unfold g at h; tauto,hne,hm⟩
 rw[←sfaf J g]
 exact add_le_add h1 h₂
lemma L40a_m173
  (q h:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x)) (hh:|h|≤(L n)^10/n)
  (U:Block n) (hu:U.card=A-1) (F D J:Fam n) (hd:∀e∈D,e.card=2→ e∈pairs U)
  (c:Prop) [Decidable c]
  (hj:∀Z∈J,Z.card=A-1∧(pairs Z∩F).card≤1∧Z∉D∧
   2≤(Z∩U).card∧Z≠U∧(c→(pairs Z∩pairs U).card≠1)):
  let B:=A-1
  let E:=L40a_m219 B F
  let p:=L40a_m218 n B q h
  let W:=powN n (1/1000000)
  let η:=powN n (-1/250)
  (∑Z∈J,allOn p (E Z\D))≤W^60*η/n+(if c then 0 else W^60/n):=by
 intro B E p W η
 let k:ℕ:=if c then 3 else 2
 have h1:(∑Z∈J,allOn p (E Z\D))≤W^15*(q*nu n B/(n:ℝ)^k)+2*W^19*(q/n):=by
  have ht:U.card≤A:=by omega
  have he:=L40a_m166 hn hs q h hq hh U ∅ ht (by simp) (by simp)
   F D J (fun e he hc=> mu.mpr (Or.inl (hd e he hc))) B k le_rfl
   (Nat.sub_le A 1) (by unfold k; split<;> omega)
  have h₂:(if B=A-1 then q else (1:ℝ))=q:=if_pos rfl
  simp only[h₂] at he
  apply he
  intro Z hz
  obtain ⟨hc,hf,hm,hi,hne,hj'⟩:=hj Z hz
  have hx:¬Z⊆U:=fun h=> hne (esc h (by omega))
  rw[Finset.union_empty]
  refine ⟨hc,hf,fun _=> hm,?_,hx,fun h=> hx (h.trans (Finset.empty_subset _))⟩
  unfold k
  split
  ·rename_i h
   by_contra hh
   have he:pairs Z∩pairs U=pairs (Z∩U):=by
    ext
    simp[pairs,mc,Finset.subset_iff]
    grind
   apply hj' h
   rw[he,pairs,cpc,show (Z∩U).card=2 by omega]
   decide
  exact hi
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw1:=L40a_m215 hw
 have hw0:=L40a_m214 hw
 have hη:0<η:=(L40a_m86 hn hs q hq hq').1
 have h₂:=L40a_m228 hw1 (by decide:25≤60)
 have h3:=(L40a_m167 hn hs q hq hq').2
 refine h1.trans ?_
 unfold k
 by_cases hc:c
 ·rw[if_pos hc,if_pos hc,add_zero]
  exact h3.2.trans (L40a_m227
   (L40a_m225 h₂ hη.le) (by positivity))
 rw[if_neg hc,if_neg hc]
 have hpp:0≤W^60*η/(n:ℝ):=div_nonneg (mul_nonneg (pow_nonneg hw0.le _) hη.le) (Nat.cast_nonneg _)
 refine le_trans ?_ (le_add_of_nonneg_left hpp)
 exact h3.1.trans (L40a_m227 h₂ (Nat.cast_nonneg _))
lemma L40a_m174 (avd:NoHits)
  (u:ThinSetup n A k H j r)
  (counts:∀q h:ℝ,0≤ q→ q≤(L n)^10*powN n (-x)→|h|≤(L n)^10/n→
  let C:=(sparseTrial A k H j r).C
  ∀i∈C,∀Q:Fam n,(Q=∅∨∃v∈C,v.2=Q)→
  let P:=i.2
  let B:=A-1
  let R:=leftV H
  let _V:=nu R.card B
  let F:=inside (H∪(P∪Q))
  let lpart:=L40a_m220 B P Q
  let rpart:=L40a_m233 B P Q
  let T:=L40a_m222 A B H (P∪Q) R
  let E0:=L40a_m219 B F
  let K:=L40a_m221 A T F (lpart∪rpart) E0
  let p:=L40a_m218 n B q h
  let X:=L40a_m223 A R F
  let Y:=L40a_m223 B R F
  let contained:=fun U V=>U∈X∧V∈Y∧V⊆U
  let share:=fun U V=>U∈Y∧V∈Y∧(pairs V∩pairs U).card=1
  let S:=fun U V=> contained U V∨contained V U∨share U V
  let Reg:=fun U=>(pairs U∩F).card≤1
  let G:=fun U V=>U≠V∧¬Disjoint (E0 U) (E0 V)∧¬S U V∧
   (¬Reg U∨(Reg V∧(U.card=A∨
    (V.card=B∧(U∉Y∨(pairs V∩pairs U).card≠1)))))
  let W:=powN n (1/1000000)
  let η:=powN n (-1/250)
  let row:=fun U=>∑V∈K with G U V,allOn p (E0 V\E0 U)
  let third:=fun U V=>
   let X:=E0 U∪E0 V
   ∑T∈K with T≠U∧T≠V∧¬Disjoint (E0 T) X,allOn p (E0 T\X)
  (Q=∅→(∑U∈T\K,allOn p (E0 U))≤ eps n/800)∧
  (∀U∈K,¬(pairs U∩F).card≤1→ row U≤W^60*η)∧
  ∀U V,S U V→ third U V≤W^100*η):
  PlantedPhi A x H k j r:=by
 apply L40a_m144 hn hs avd u
 intro q h hq hq' hh C i hi Q hQ P B R V F lpart rpart T E0 K p X Y contained share S Reg G W η row third
 obtain ⟨ho,hz,ht⟩:=counts q h hq hq' hh i hi Q hQ
 refine ⟨ho,?_,ht⟩
 obtain ⟨hp,hp2,hpd,_⟩:=L40a_m45 u i.2 (Or.inr ⟨i,hi,rfl⟩)
 obtain ⟨hqcard,hq2,hqd,_⟩:=L40a_m45 u Q hQ
 refine L40a_m148 hn hs H P Q u.ht.1 hp hqcard hpd hqd hp2 hq2 q h hq hq' hh row ?_ ?_ hz
 all_goals
  have hA:=(L40a_m41 hn hs).1
  have hB:=L40a_m238 hA
  have hAB:=L40a_m217 hA
  have hU (U:Block n) (hu:U∈K):U.card=A∨U.card=B:=L40a_m224 (mf.mp hu).1
  intro U hu hf hc
  let J:=K.filter (G U)
  have hj (Z) (hz:Z∈J):Z∈K∧G U Z:=mf.mp hz
  have hd:∀e∈E0 U,e.card=2→ e∈pairs U:=L40a_m169 U B hB F
 ·have hr:(∑Z∈J,allOn p (E0 Z\E0 U))≤W^25/n+(if U∈X then 0 else W*q):=by
   apply L40a_m172 hn hs q h hq hq' hh U hc F (E0 U) J hd (U∈X)
   intro Z hz
   obtain ⟨hz,hne,had,hS,hg⟩:=hj Z hz
   have h':=L40a_m168 Z U B hB F hne.symm
   have hi:2≤(Z∩U).card:=h'.2.2 (fun h=> had h.symm)
   have hr:Reg Z:=(hg.resolve_left (fun hn=> hn hf)).1
   refine ⟨hU Z hz,hr,h'.1,hi,hne.symm,?_⟩
   intro hx hzu
   have hzb:Z.card=B:=
    (hU Z hz).resolve_left fun h=> hne.symm (esc hzu (by omega))
   obtain ⟨h1,h₂⟩:=mf.mp hx
   have hy:Z∈Y:=by
    refine mf.mpr ⟨mc.mpr
     ⟨hzu.trans (mc.mp h1).1,hzb⟩,?_⟩
    apply disjoint_of_subset_left _ h₂
    intro e he
    obtain ⟨ha,hb⟩:=mc.mp he
    exact mc.mpr ⟨ha.trans hzu,hb⟩
   exact hS (Or.inl ⟨hx,hy,hzu⟩)
  have hw:=L40a_m215 (L40a_m42 hn).1
  exact hr.trans (add_le_add (L40a_m227
   (L40a_m228 hw (by decide:25≤60)) (by positivity)) le_rfl)
 apply L40a_m173 hn hs q h hq hq' hh U hc F (E0 U) J hd (U∈Y)
 intro Z hz
 obtain ⟨hz,hne,had,hS,hg⟩:=hj Z hz
 have h':=L40a_m168 Z U B hB F hne.symm
 have hi:2≤(Z∩U).card:=h'.2.2 (fun h=> had h.symm)
 obtain ⟨hr,hz'⟩:=hg.resolve_left (fun hn=> hn hf)
 obtain ⟨hz1,hz2⟩:=hz'.resolve_left (by intro he; omega)
 exact ⟨hz1,hr,h'.1 hz1,hi,hne.symm,fun h=> hz2.resolve_left (fun h'=> h' h)⟩
lemma L40a_m175:
  L n≤((A-1:ℕ):ℝ):=by
 have hw:powN n (1/1000000)≤ n:=(L40a_m42 hn).2.2.1
 have hn0:=zero_lt_one.trans (L40a_m40 hn).1
 have he:=L40a_m59 hn hs
 rw[div_le_div_iff₀ (by unfold pwr; positivity) (by positivity)] at he
 have h':(n:ℝ)≤ pwr (A-1):=by
  apply le_of_mul_le_mul_left _ hn0
  linarith only[he,L40a_m225 hw (by unfold pwr; positivity:0≤ pwr (A-1)),
   sq_nonneg (n:ℝ)]
 by_contra hh
 have hh':=rpow_lt_rpow_of_exponent_lt one_lt_two (lt_of_not_ge hh)
 rw[rpow_natCast,(L40a_m150 hn).2.1] at hh'
 unfold pwr at h'
 linarith only[hh',h']
lemma L40a_m176
  (m:ℕ) (hm:A-1≤4*m+16) (w:ℝ) (hw:w*2^m≤2):
  w≤ powN n (-1/250):=by
 have h1:((A-1:ℕ):ℝ)≤4*(m:ℝ)+16:=mod_cast hm
 have h₂:(1:ℝ)≤L n*(-1/250)+(m:ℝ):=by
  linarith only[h1,L40a_m175 hn hs,(L40a_m40 hn).2.1]
 apply le_of_mul_le_mul_right _ (show 0<(2:ℝ)^m by positivity)
 refine hw.trans ?_
 have h:=rpow_le_rpow_of_exponent_le L40a_m230 h₂
 rw[rpow_one,rpow_add L40a_m231,rpow_mul L40a_m229,
  (L40a_m150 hn).2.1,rpow_natCast] at h
 exact h
lemma L40a_m181
  (H P Q:Fam n) (hp:disj P) (hq:disj Q)
  (q h:ℝ) (hq0:0≤ q) (hq':q≤(L n)^10*powN n (-x))
  (hh:|h|≤(L n)^10/n) (D J:Fam n):
  let B:=A-1
  let R:=leftV H
  let _V:=nu R.card B
  let F:=inside (H∪(P∪Q))
  let lpart:=L40a_m220 B P Q
  let rpart:=L40a_m233 B P Q
  let T:=L40a_m222 A B H (P∪Q) R
  let E0:=L40a_m219 B F
  let K:=L40a_m221 A T F (lpart∪rpart) E0
  let p:=L40a_m218 n B q h
  let W:=powN n (1/1000000)
  let η:=powN n (-1/250)
  J⊆K→(D.card:ℝ)≤4*W→
  (∀Z∈J,¬Disjoint D (E0 Z)∧(Z.card=B→Z∉D)∧
   4*((pairs Z\F)∩D).card≤3*B+4∧
   ((pairs Z∩F).card≤1→((pairs Z\F)∩D).card≤2))→
  (∑Z∈J,allOn p (E0 Z\D))≤W^10*η:=by
 intro B R V F lpart rpart T E0 K p W η hj hd0 hJ
 have hn1:=(L40a_m40 hn).1
 have hd:=(L40a_m40 hn).2.2.1
 have hA:=(L40a_m41 hn hs).1
 have ht:10000≤W:=(L40a_m42 hn).1
 have ht1:=L40a_m215 ht
 have ht0:=L40a_m214 ht
 have hn0:=zero_lt_one.trans hn1
 have hAB:A=B+1:=L40a_m216 hA
 have hB:=L40a_m238 hA
 obtain ⟨hh0,hh1,_⟩:=L40a_m60 hn hs h hh
 have hU (U:Block n) (hu:U∈K):U.card=A∨U.card=B:=L40a_m224 (mf.mp hu).1
 have hK (U) (hu:U∈K):=L40a_m245 U hu
 obtain ⟨hdA,haux⟩:=L40a_m246 hn hs q hq0 hq'
 obtain ⟨hη,hη1,_,hqη,_,_,hq1⟩:=L40a_m86 hn hs q hq0 hq'
 change 0<η at hη
 change 1≤η*n at hη1
 let w:=fun Z=> allOn p (E0 Z\D)/8
 have hf (Z) (hz:Z∈J):
   w Z≤η∧((pairs Z∩F).card≤1→
    w Z≤4*(if Z.card=B then q else 1)*(2:ℝ)^(-d Z.card)):=by
  have hu:=hU Z (hj hz)
  obtain ⟨_,hm,hc,hf⟩:=hJ Z hz
  let m:=(pairs Z\(F∪D)).card
  let a:=if Z.card=B then q else 1
  have ha:0≤ a:=by unfold a; split<;> positivity
  have ha':a≤1:=by unfold a; split; exact hqη.trans hq1; exact le_rfl
  have he:(pairs Z\F)\D=pairs Z\(F∪D):=by
   ext
   simp only[msd,mu]
   exact ⟨fun h=>⟨h.1.1,fun h'=> h'.elim h.1.2 h.2⟩,
    fun h=>⟨⟨h.1,fun h'=> h.2 (Or.inl h')⟩,fun h'=> h.2 (Or.inr h')⟩⟩
  have h1:=card_sdiff_add_card_inter (pairs Z\F) D
  rw[he] at h1
  change m+_=_ at h1
  have h₂:B≤(pairs Z\F).card:=by
   apply L40a_m57 F Z B hB (L40a_m247 hu).1
   rcases hK Z (hj hz) with h | ⟨ha,Y,_,hb,_,he⟩
   ·exact Or.inl h
   exact Or.inr ⟨ha.trans hAB,Y,hb,he⟩
  have h3:0≤ allOn p (E0 Z\D)∧allOn p (E0 Z\D)*2^m≤2*a:=
   L40a_m158 hn hs q h hq0 hh Z.card (L40a_m247 hu).2 Z rfl F D hm
  constructor
  ·have h4:=L40a_m176 hn hs m (by omega) _ (h3.2.trans (by linarith only[ha']))
   unfold w
   change allOn p (E0 Z\D)≤η at h4
   linarith only[h4,h3.1]
  intro hr
  have h4:=card_sdiff_add_card_inter (pairs Z) F
  rw[show (pairs Z).card=Z.card.choose 2 from cpc _ Z] at h4
  have h5:=hf hr
  have ht:=L40a_m159 m 3 Z.card (by omega) _ a h3.1 ha h3.2
  change allOn p (E0 Z\D)/8≤4*a*(2:ℝ)^(-d Z.card)
  linarith only[ht]
 have hx (e):(∑Z∈J with e∈E0 Z,w Z)≤45*W^3*η:=by
  have h1:=L40a_m70 A B hAB hB J P Q F hp hq E0 (fun _=> rfl)
   (fun Z hz=> hU Z (hj hz)) (fun Z hz=> hK Z (hj hz))
   w η q hη.le hq0 (fun Z hz=>(hf Z hz).1) (fun Z hz=>(hf Z hz).2) hd e
  have h₂:=(haux n le_rfl).1
  have h3:40*W^3/(n:ℝ)≤40*W^3*η:=by
   rw[div_eq_mul_inv,←one_div]
   exact L40a_m226 ((div_le_iff₀ hn0).mpr hη1) (by positivity)
  linarith only[h1,h₂,h3,show 0≤W/(n:ℝ)^2 by positivity,
   L40a_m225 (one_le_pow₀ (n:=3) ht1) hη.le]
 have hw (Z) (_:Z∈J):0≤ w Z:=div_nonneg
  (prod_nonneg (fun e _=>(L40a_m31 q h hq0 B e).1)) (by norm_num)
 have ht':=(L40a_m71 J E0 w hw _ hx D).trans
  (L40a_m225 hd0 (by positivity))
 have he:J.filter (fun Z=>¬Disjoint D (E0 Z))=J:=by
  ext Z
  exact ⟨fun h=>(mf.mp h).1,
   fun h=> mf.mpr ⟨h,(hJ Z h).1⟩⟩
 rw[he] at ht'
 unfold w at ht'
 rw[←sum_div] at ht'
 have hw1:1440*W^4≤W^10:=L40a_m250 ht (by norm_num) (by decide)
 linarith only[ht',L40a_m225 hw1 hη.le]
lemma L40a_m182
  (F:Fam n) (U:Block n) (hu:U.card≤A):
  let B:=A-1
  let E:=(pairs U\F)∪(if U.card=B then {U} else ∅)
  (E.card:ℝ)≤2*powN n (1/1000000):=by
 intro B E
 let W:=powN n (1/1000000)
 have h1:E.card≤A.choose 2+1:=by
  refine (card_union_le _ _).trans ?_
  have h:=clc (sdiff_subset (s:=pairs U) (t:=F))
  rw[pairs,cpc] at h
  have:=Nat.choose_le_choose 2 hu
  split<;> simp[pairs]<;> omega
 have h₂:d A≤W:=
  (show d A≤(A:ℝ)^2 by unfold d; exact_mod_cast Nat.choose_le_pow A 2).trans
   (L40a_m53 hn hs).2.2.2.2.1
 have h3:(E.card:ℝ)≤ d A+1:=by unfold d; exact_mod_cast h1
 have h4:10000≤W:=(L40a_m42 hn).1
 change _≤2*W
 linarith only[h₂,h3,h4]
lemma L40a_m183
  (q h:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x)) (hh:|h|≤(L n)^10/n)
  (U V:Block n) (F J:Fam n)
  (huv:(U.card=A∧V⊆U)∨(V.card=A∧U⊆V)∨
   (U.card=A-1∧V.card=A-1∧(U∩V).card≤2)):
  let B:=A-1
  let E:=L40a_m219 B F
  let p:=L40a_m218 n B q h
  let W:=powN n (1/1000000)
  let D:=E U∪E V
  (∀Z∈J,(Z.card=A∨Z.card=B)∧(pairs Z∩F).card≤1∧
   Z≠U∧Z≠V∧¬Disjoint (E Z) D)→
  (∑Z∈J,allOn p (E Z\D))≤W^25/n+W*q:=by
 intro B E p W D hj
 have hA:=(L40a_m41 hn hs).1
 have hb:=L40a_m238 hA
 have hd (e) (he:e∈D) (hc:e.card=2):e∈pairs U∪pairs V:=by
  rcases mu.mp he with h | h
  ·exact mu.mpr (Or.inl (L40a_m169 U B hb F e h hc))
  exact mu.mpr (Or.inr (L40a_m169 V B hb F e h hc))
 have hj' (Z) (hz:Z∈J):(Z.card=B→Z∉D)∧2≤(Z∩(U∪V)).card:=by
  obtain ⟨_,_,hu,hv,had⟩:=hj Z hz
  have h1:=L40a_m168 Z U B hb F hu
  have h₂:=L40a_m168 Z V B hb F hv
  constructor
  ·intro h hz'
   exact (mu.mp hz').elim (h1.1 h) (h₂.1 h)
  unfold D at had
  rw[disjoint_union_right] at had
  rw[inter_union_distrib_left]
  by_cases hh:Disjoint (E Z) (E U)
  ·exact (h₂.2.2 (fun h=> had ⟨hh,h⟩)).trans (clc subset_union_right)
  exact (h1.2.2 hh).trans (clc subset_union_left)
 have hs1 (X:Block n) (hx:X.card=A) (he:U∪V=X)
   (hx':X=U∨X=V):
   (∑Z∈J,allOn p (E Z\D))≤W^25/n+W*q:=by
  have hd' (e) (h:e∈D) (hc:e.card=2):e∈pairs X:=by
   rw[←he]
   rcases mu.mp (hd e h hc) with h | h
   ·exact mc.mpr
     ⟨(mc.mp h).1.trans subset_union_left,hc⟩
   exact mc.mpr
    ⟨(mc.mp h).1.trans subset_union_right,hc⟩
  have h':=L40a_m172 hn hs q h hq hq' hh X hx F D J hd' False
  simp only[if_false] at h'
  apply h'
  intro Z hz
  obtain ⟨hc,hf,hu,hv,_⟩:=hj Z hz
  obtain ⟨hm,hi⟩:=hj' Z hz
  rw[he] at hi
  exact ⟨hc,hf,hm,hi,by rcases hx' with rfl|rfl<;> assumption,fun h=> h.elim⟩
 rcases huv with ⟨ha,h⟩ | ⟨ha,h⟩ | ⟨ha,hb,hc⟩
 ·exact hs1 U ha (union_eq_left.mpr h) (Or.inl rfl)
 ·exact hs1 V ha (by rw[Finset.union_comm,union_eq_left.mpr h]) (Or.inr rfl)
 have hw:0≤W:=by unfold W powN; positivity
 refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hw hq))
 apply L40a_m170 hn hs q h hq hq' hh U V (ha.le.trans (Nat.sub_le A 1)) (hb.le.trans (Nat.sub_le A 1)) hc F D J hd
 intro Z hz
 obtain ⟨hZ,hf,hu,hv,_⟩:=hj Z hz
 obtain ⟨hm,hi⟩:=hj' Z hz
 unfold B at hZ
 exact ⟨hZ,hf,hm,hi,fun h=> hu (esc h (ha.le.trans (L40a_m247 hZ).1)),
  fun h=> hv (esc h (hb.le.trans (L40a_m247 hZ).1))⟩
lemma L40a_m184
  (q:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x)):
  let W:=powN n (1/1000000)
  let η:=powN n (-1/250)
  W^25/n+W*q+W^10*η≤W^100*η:=by
 intro W η
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw1:=L40a_m215 hw
 have hw0:=L40a_m214 hw
 have hn0:=zero_lt_one.trans (L40a_m40 hn).1
 obtain ⟨hη,hη1,_,hq1,_⟩:=L40a_m86 hn hs q hq hq'
 change 0<η at hη
 change q≤W*η at hq1
 have ht:3*W^25≤W^100:=L40a_m250 hw (by norm_num) (by decide)
 have h1:W^25/(n:ℝ)≤W^25*η:=by
  rw[div_eq_mul_inv,←one_div]
  exact L40a_m226 ((div_le_iff₀ hn0).mpr hη1) (by positivity)
 have h₂ (i:ℕ) (hi:i≤25):=
  L40a_m225 (L40a_m228 hw1 hi) hη.le
 linarith only[h1,h₂ 2 (by decide),h₂ 10 (by decide),L40a_m225 ht hη.le,
  L40a_m226 hq1 hw0.le]
lemma L40a_m198
  (H P:Fam n) (hH:regular n A H)
  (hp1:disj P) (hp2:∀U∈P,U.card≤A-1) (hp3:admissS H P)
  (s:ℕ) (hs':s≤A) (J:Fam n) (a:ℝ) (ha:0≤ a) (f:Block n→ℝ):
  let M:=H∪P
  let F:=inside M
  let W:=powN n (1/1000000)
  (∀U∈J,U.card=s∧500000<(pairs U∩F).card∧
   (∀D∈M,((U∩D).card:ℝ)≤(3/2)*L n)∧
   f U≤4*a*(2:ℝ)^(-d s)*2^(pairs U∩F).card)→
  (∑U∈J,f U)≤W^15*(a*nu n s/(n:ℝ)^2):=by
 intro M F W hj
 obtain ⟨hm,_⟩:=L40a_m186 H P A hH hp1 hp3
 obtain ⟨X,hx,hx'⟩:=L40a_m188 H P A hH hp1 hp3
 let N:=fun C:Block n=>C.biUnion (fun a=> unionV (M.filter (fun U=> a∈U)))
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw0:=L40a_m214 hw
 have h0:(A:ℝ)^2≤W:=(L40a_m53 hn hs).2.2.2.2.1
 have h1:(s:ℝ)≤W:=by
  refine (Nat.cast_le.mpr hs').trans ?_
  have hA:1≤(A:ℝ):=L40a_m237 (L40a_m41 hn hs).1
  nlinarith only[h0,hA]
 have hM (U) (hu:U∈M):U.card≤A:=by
  rcases mu.mp hu with h|h
  ·exact (hH.2.1 _ h).1.le
  exact (hp2 U h).trans (Nat.sub_le A 1)
 have hd (C:Block n) (hc:C.card≤ s):((N C).card:ℝ)≤W^2:=by
  have h:((N C).card:ℝ)≤1101*(A:ℝ)^2:=by
   exact_mod_cast L40a_m191 M A hM hm C (hc.trans hs')
  rw[sq W]
  exact h.trans (mul_le_mul (by linarith only[hw]) h0 (sq_nonneg _) hw0.le)
 apply L40a_m154 hn J s 2 (by decide)
  ((Nat.cast_le.mpr hs').trans (L40a_m53 hn hs).2.2.2.1) h1 f a ha N hd
 intro Z hz
 obtain ⟨hc,hr,hz',hf⟩:=hj Z hz
 obtain ⟨C,hC,hN,hi⟩:=L40a_m190 M Z
 obtain ⟨h₂,h3⟩:=L40a_m194 hn M hm X hx hx' Z C hi hz'
 refine ⟨hc,C,hC,hN,?_,(pairs Z∩F).card,hf,h₂,h3⟩
 by_contra hl
 have h:(pairs Z∩F).card≤500000:=h₂ (by omega)
 omega
lemma L40a_m199
  (H P:Fam n) (hH:regular n A H)
  (hp:P.card≤ n) (hp1:disj P) (hp2:∀U∈P,U.card≤A-1) (hp3:admissS H P)
  (s:ℕ) (hs0:A-1≤ s) (hs1:s≤A) (J:Fam n)
  (a:ℝ) (ha:0≤ a) (f:Block n→ℝ):
  let M:=H∪P
  let F:=inside M
  let W:=powN n (1/1000000)
  (∀U∈J,U.card=s∧2≤(pairs U∩F).card∧
   (∀D∈M,((U∩D).card:ℝ)≤(3/2)*L n)∧
   0≤ f U∧f U*2^(pairs U\F).card≤2*a)→
  (∑U∈J,f U)≤W^16*(a*nu n s/(n:ℝ)^2):=by
 intro M F W hj
 have hp₀:disj (∅:Fam n):=by simp[disj]
 have h0:=L40a_m96 hn hs H P ∅ hH hp (by simp) hp1 hp₀ hp2 (by simp)
 simp only[Finset.union_empty] at h0
 obtain ⟨hn1,hw,hA,_,_,_,hF,hd⟩:=h0
 have hf:F⊆pairs univ:=L40a_m22 _
 have hs':4≤ s:=by have:=(L40a_m41 hn hs).1; omega
 let G:=fun U=>(pairs U∩F).card≤500000
 have hw1:=L40a_m213 hw
 have hb (U) (hu:U∈J):f U≤4*a*(2:ℝ)^(-d s)*2^(pairs U∩F).card:=by
  obtain ⟨hc,_,_,h1,h₂⟩:=hj U hu
  have he:=card_sdiff_add_card_inter (pairs U) F
  rw[show (pairs U).card=s.choose 2 by rw[pairs,cpc,hc]] at he
  exact L40a_m159 _ _ _ he.symm.le _ _ h1 ha h₂
 have h1:(∑U∈J with G U,f U)≤4*W^13*(a*nu n s/(n:ℝ)^2):=by
  apply L40a_m197 hn s hs' F _ hf hn1 ((Nat.cast_le.mpr hs1).trans hA) hF hd a ha f
  intro U hu
  obtain ⟨hu,hr⟩:=mf.mp hu
  exact ⟨(hj U hu).1,(hj U hu).2.1,hr,hb U hu⟩
 have h₂:(∑U∈J with ¬G U,f U)≤W^15*(a*nu n s/(n:ℝ)^2):=by
  apply L40a_m198 hn hs H P hH hp1 hp2 hp3 s hs1 _ a ha f
  intro U hu
  obtain ⟨hu,hr⟩:=mf.mp hu
  exact ⟨(hj U hu).1,lt_of_not_ge hr,(hj U hu).2.2.1,hb U hu⟩
 rw[←sfaf J G]
 refine (add_le_add h1 h₂).trans ?_
 rw[←add_mul]
 apply L40a_m225 _ (by unfold nu; positivity)
 change 1000≤W at hw
 linarith only[L40a_m228 hw1 (show 13≤15 by decide),
  L40a_m225 hw (by positivity:0≤W^15),show 0≤W^15 by positivity]
lemma L40a_m201
  (F J:Fam n) (D:Block n) (hd:D.card≤A-1)
  (hf:pairs D⊆F) (hw:∀a,((F.filter (fun e=> a∈e)).card:ℝ)≤
   (powN n (1/1000000))^2) (f:Block n→ℝ):
  let _B:=A-1
  let W:=powN n (1/1000000)
  (∀Z∈J,Z.card=A∧(Z\D).card=1∧pairs Z∩F≠pairs D∧0≤ f Z∧
    f Z*((2:ℝ)^(Z∩D).card)^(Z\D).card≤4*1*W^(Z\D).card)→
  (∑Z∈J,f Z)≤4*W^5/(n:ℝ)^2:=by
 intro B W hj
 have hA:=(L40a_m41 hn hs).1
 have hAB:A=B+1:=L40a_m216 hA
 have hW:10000≤W:=(L40a_m42 hn).1
 have hW0:=L40a_m214 hW
 have hn0:=zero_lt_one.trans (L40a_m40 hn).1
 have hB:(B:ℝ)≤W:=
  (Nat.cast_le.mpr (Nat.sub_le A 1)).trans (L40a_m241 hA (L40a_m53 hn hs).2.2.2.2.1)
 have hd' (Z) (hz:Z∈J):D.card=B∧D⊆Z∧(Z∩D).card=B:=by
  obtain ⟨ha,h1,_⟩:=hj Z hz
  have he:=card_sdiff_add_card_inter Z D
  have ht:(Z∩D).card≤D.card:=clc inter_subset_right
  change D.card≤B at hd
  have h:Z∩D=D:=esc inter_subset_right (by omega)
  exact ⟨by omega,fun a ha=>(mi.mp (show a∈Z∩D by rw[h]; exact ha)).1,
   by omega⟩
 have h1:(J.card:ℝ)≤2*W^3:=by
  by_cases hJ:J.Nonempty
  ·obtain ⟨U,hu⟩:=hJ
   have hD:=(hd' U hu).1
   let K:=(univ:Block n).powersetCard (B+1)
   let X:=K.filter (fun Z=>D⊆Z)
   let Y:=K.filter (fun Z=>D⊆Z∧pairs Z∩F=pairs D)
   have hx:X.card=n-B:=by
    unfold X K
    rw[L40a_m76 _ D (subset_univ _) _ (by omega),
     card_univ,Fintype.card_fin,hD]
    simp
   have hy:(n:ℝ)-Y.card≤2*W^3:=
    (L40a_m101 D F B hD hf W (L40a_m215 hW) hB hw).2
   have hs:Y⊆X:=by
    intro Z hz
    obtain ⟨hz,h,_⟩:=mf.mp hz
    exact mf.mpr ⟨hz,h⟩
   have ht:J⊆X\Y:=by
    intro Z hz
    obtain ⟨ha,_,hne,_⟩:=hj Z hz
    exact msd.mpr ⟨mf.mpr
     ⟨mc.mpr ⟨subset_univ _,ha.trans hAB⟩,(hd' Z hz).2.1⟩,
     fun h=> hne (mf.mp h).2.2⟩
   have h:=clc ht
   rw[card_sdiff_of_subset hs] at h
   have h':=clc hs
   have h'':(J.card:ℝ)+Y.card≤ n:=by exact_mod_cast (show J.card+Y.card≤ n by omega)
   linarith only[h'',hy]
  rw[not_nonempty_iff_eq_empty.mp hJ,card_empty,Nat.cast_zero]
  positivity
 have ht (Z) (hz:Z∈J):f Z≤2*W^2/(n:ℝ)^2:=by
  obtain ⟨_,hl,_,_,h⟩:=hj Z hz
  rw[hl,(hd' _ hz).2.2,pow_one,pow_one,mul_one] at h
  have he:f Z≤4*W/pwr B:=(le_div_iff₀ (by unfold pwr; positivity)).mpr h
  have h₂:2/pwr B≤W/(n:ℝ)^2:=L40a_m59 hn hs
  calc
   _≤4*W/pwr B:=he
   _=2*W*(2/pwr B):=by ring
   _≤2*W*(W/(n:ℝ)^2):=L40a_m226 h₂ (by positivity)
   _=_:=by ring
 have h₂:=sls ht
 rw[sum_const,nsmul_eq_mul] at h₂
 exact h₂.trans ((L40a_m225 h1 (by positivity)).trans (le_of_eq (by ring)))
lemma L40a_m202
  (F J:Fam n) (D:Block n) (hd:D.card≤A-1)
  (hf:pairs D⊆F) (hw:∀a,((F.filter (fun e=> a∈e)).card:ℝ)≤
   (powN n (1/1000000))^2) (f:Block n→ℝ):
  let B:=A-1
  let W:=powN n (1/1000000)
  (∀Z∈J,Z.card=A∧((D.card=B∧D⊆Z)→ pairs Z∩F≠pairs D)∧
    (3/2)*L n≤((Z∩D).card:ℝ)∧0≤ f Z∧
    f Z*((2:ℝ)^(Z∩D).card)^(Z\D).card≤4*1*W^(Z\D).card)→
  (∑Z∈J,f Z)≤W^20/(n:ℝ)^2:=by
 intro B W hj
 have hA:=(L40a_m41 hn hs).1
 have hAB:A=B+1:=L40a_m216 hA
 change D.card≤B at hd
 let G:=fun Z=>(Z\D).card≤1
 have h1:(∑Z∈J with G Z,f Z)≤4*W^5/(n:ℝ)^2:=by
  apply L40a_m201 hn hs F _ D hd hf hw f
  intro Z hz
  obtain ⟨hz,h⟩:=mf.mp hz
  obtain ⟨hc,hf,_,h1,h₂⟩:=hj Z hz
  have he:=card_sdiff_add_card_inter Z D
  have ht:(Z∩D).card≤D.card:=clc inter_subset_right
  unfold G at h
  have hs:Z∩D=D:=esc inter_subset_right (by omega)
  have hD:D⊆Z:=fun a ha=>(mi.mp
   (show a∈Z∩D by rw[hs]; exact ha)).1
  exact ⟨hc,by omega,hf ⟨by omega,hD⟩,h1,h₂⟩
 have h₂:(∑Z∈J with ¬G Z,f Z)≤W^19*(1/(n:ℝ)^2):=by
  apply L40a_m157 hn hs D _ A 2 le_rfl (by omega) le_rfl (by omega) f 1 zero_le_one
  intro Z hz
  obtain ⟨hz,h⟩:=mf.mp hz
  obtain ⟨hc,_,hi,_,h₂⟩:=hj Z hz
  unfold G at h
  exact ⟨hc,by omega,hi,h₂⟩
 have hW:10000≤W:=(L40a_m42 hn).1
 have hW1:=L40a_m215 hW
 rw[←sfaf J G]
 refine (add_le_add h1 h₂).trans ?_
 rw[←mul_div_assoc,mul_one,←add_div]
 apply L40a_m227 _ (by positivity)
 linarith only[L40a_m228 hW1 (by decide:5≤19),
  L40a_m225 hW (show 0≤W^19 by positivity),show 0≤W^19 by positivity]
lemma L40a_m204
  (H P:Fam n) (hH:regular n A H)
  (hp:P.card≤ n) (hp1:disj P) (hp2:∀U∈P,U.card≤A-1) (hp3:admissS H P)
  (s:ℕ) (hs0:A-1≤ s) (hs1:s≤A) (J:Fam n)
  (a:ℝ) (ha:0≤ a) (ha':s=A→ a=1) (f:Block n→ℝ):
  let M:=H∪P
  let F:=inside M
  let W:=powN n (1/1000000)
  (∀Z∈J,Z.card=s∧2≤(pairs Z∩F).card∧(∀D∈M,¬Z⊆D)∧
   (s=A→∀D∈P,(D.card=A-1∧D⊆Z)→ pairs Z∩F≠pairs D)∧
   0≤ f Z∧f Z*2^(pairs Z\F).card≤2*a)→
  (∑Z∈J,f Z)≤W^16*(a*nu n s/(n:ℝ)^2)+H.card*(W^19*(a/n))+
   P.card*(if s=A then W^20/(n:ℝ)^2 else W^19*(a/n)):=by
 intro M F W hj
 have hp₀:disj (∅:Fam n):=by simp[disj]
 have h0:=L40a_m96 hn hs H P ∅ hH hp (by simp) hp1 hp₀ hp2 (by simp)
 simp only[Finset.union_empty] at h0
 obtain ⟨_,_,_,_,_,_,_,hd⟩:=h0
 obtain ⟨hm,hm'⟩:=L40a_m186 H P A hH hp1 hp3
 let G:=fun D Z:Block n=>(3/2)*L n≤((Z∩D).card:ℝ)
 have ht (D) (hD:D∈M) (Z) (hz:Z∈J):
   f Z*((2:ℝ)^(Z∩D).card)^(Z\D).card≤4*a*W^(Z\D).card:=
  L40a_m200 M Z D hD hm hm' hn _ a (hj Z hz).2.2.2.2.1 ha (hj Z hz).2.2.2.2.2
 have h1 (D) (hD:D∈M) (hc:D.card≤A):
   (∑Z∈J with G D Z,f Z)≤W^19*(a/n):=by
  have h:(∑Z∈J with G D Z,f Z)≤W^19*(a/(n:ℝ)^1):=by
   apply L40a_m157 hn hs D _ s 1 (by decide) hs0 hs1 hc f a ha
   intro Z hz
   obtain ⟨hz,h⟩:=mf.mp hz
   have hx:=(hj Z hz).2.2.1 D hD
   rw[Finset.subset_iff] at hx
   push Not at hx
   obtain ⟨z,hz',hz''⟩:=hx
   have he:(Z\D).Nonempty:=⟨z,msd.mpr ⟨hz',hz''⟩⟩
   exact ⟨(hj Z hz).1,card_pos.mpr he,h,ht D hD Z hz⟩
  rwa [pow_one] at h
 apply L40a_m203 J H P G f (fun Z hz=>(hj Z hz).2.2.2.2.1)
 ·apply L40a_m199 hn hs H P hH hp hp1 hp2 hp3 s hs0 hs1 _ a ha f
  intro Z hz
  obtain ⟨hz,h⟩:=mf.mp hz
  obtain ⟨hc,hf,_,_,h'⟩:=hj Z hz
  exact ⟨hc,hf,fun D hD=> le_of_not_ge (h D hD),h'⟩
 ·intro D hD
  exact h1 D (mu.mpr (Or.inl hD)) (hH.2.1 _ hD).1.le
 intro D hD
 have hD':D∈M:=mu.mpr (Or.inr hD)
 have hc:=hp2 _ hD
 split
 ·rename_i hs'
  have hf:pairs D⊆F:=fun _ h=> mbu.mpr ⟨D,hD',h⟩
  apply L40a_m202 hn hs F _ D hc hf hd f
  intro Z hz
  obtain ⟨hz,h⟩:=mf.mp hz
  obtain ⟨hc,_,_,h3,h4,_⟩:=hj Z hz
  have h5:=ht D hD' Z hz
  rw[ha' hs'] at h5
  exact ⟨hc.trans hs',h3 hs' D hD,h,h4,h5⟩
 exact h1 D hD' (by omega)
lemma L40a_m205
  (q:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x))
  (H P:Fam n) (hH:regular n A H) (hp:P.card≤ n):
  let W:=powN n (1/1000000)
  let B:=A-1
  (W^16*(1*nu n A/(n:ℝ)^2)+H.card*(W^19*(1/n))+P.card*(W^20/(n:ℝ)^2))+
  (W^16*(q*nu n B/(n:ℝ)^2)+H.card*(W^19*(q/n))+P.card*(W^19*(q/n)))≤ eps n/800:=by
 intro W B
 let η:=powN n (-1/250)
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw0:=L40a_m214 hw
 have hw1:=L40a_m215 hw
 have hn0:=zero_lt_one.trans (L40a_m40 hn).1
 obtain ⟨hη,hη1,hμ,hq1,_,hε,_⟩:=L40a_m86 hn hs q hq hq'
 change 0<η at hη
 change 1≤η*n at hη1
 change nu n A≤η*n at hμ
 change q≤W*η at hq1
 change W^999*η≤ eps n/800 at hε
 have hμ1:=(L40a_m41 hn hs).2.2
 have hV:q*nu n B≤W^2*n:=(L40a_m54 hn hs n le_rfl q hq hq').2.2.2.2
 have hH0:(H.card:ℝ)≤2*(η*n):=
  hH.1.trans (L40a_m226 hμ L40a_m229)
 have hH1:(H.card:ℝ)≤2*(n:ℝ):=
  hH.1.trans (L40a_m226 hμ1 L40a_m229)
 have hp₀:(P.card:ℝ)≤ n:=Nat.cast_le.mpr hp
 have h1:W^16*(1*nu n A/(n:ℝ)^2)≤W^16*η:=by
  apply L40a_m226 _ (by positivity)
  rw[one_mul,div_le_iff₀ (by positivity)]
  linarith only[hμ1,L40a_m225 hη1 hn0.le]
 have h₂:H.card*(W^19*(1/n))≤2*W^19*η:=by
  refine (L40a_m225 hH0 (by positivity)).trans ?_
  exact le_of_eq (by field_simp)
 have h3:P.card*(W^20/(n:ℝ)^2)≤W^20*η:=by
  refine (L40a_m225 hp₀ (by positivity)).trans ?_
  rw[←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only[L40a_m226 hη1 (by positivity:0≤W^20*n)]
 have h4:W^16*(q*nu n B/(n:ℝ)^2)≤W^18*η:=by
  have h0:=L40a_m226 hη1 (by positivity:0≤W^2*n)
  rw[show W^18*η=W^16*(W^2*η) by ring]
  apply L40a_m226 _ (by positivity)
  rw[div_le_iff₀ (by positivity)]
  linarith only[hV,h0]
 have h5:H.card*(W^19*(q/n))≤2*W^20*η:=by
  calc
   _≤2*(n:ℝ)*(W^19*(W*η/n)):=by gcongr
   _=_:=by field_simp
 have h6:P.card*(W^19*(q/n))≤W^20*η:=by
  calc
   _≤(n:ℝ)*(W^19*(W*η/n)):=by gcongr
   _=_:=by field_simp
 have h7:8*W^20≤W^999:=L40a_m250 hw (by norm_num) (by decide)
 have h8 (i:ℕ) (hi:i≤20):=
  L40a_m225 (L40a_m228 hw1 hi) hη.le
 linarith only[h1,h₂,h3,h4,h5,h6,h8 16 (by decide),h8 18 (by decide),
  h8 19 (by decide),L40a_m225 h7 hη.le,hε]
lemma L40a_m206
  (H P:Fam n) (hH:regular n A H)
  (_hp:P.card≤ n) (_hp1:disj P) (hp2:∀U∈P,U.card≤A-1) (_hp3:admissS H P)
  (q h:ℝ) (hq:0≤ q) (_hq':q≤(L n)^10*powN n (-x))
  (hh:|h|≤(L n)^10/n):
  let B:=A-1
  let R:=leftV H
  let F:=inside (H∪P)
  let T:=L40a_m222 A B H P R
  let E0:=L40a_m219 B F
  let K:=L40a_m221 A T F (P.filter fun U=>U.card=B) E0
  let p:=L40a_m218 n B q h
  ∀U∈T\K,
   (U.card=A∨U.card=B)∧2≤(pairs U∩F).card∧
   (∀D∈H∪P,¬U⊆D)∧
   (U.card=A→∀D∈P,(D.card=B∧D⊆U)→ pairs U∩F≠pairs D)∧
   0≤ allOn p (E0 U)∧
   allOn p (E0 U)*2^(pairs U\F).card≤2*(if U.card=B then q else 1):=by
 intro B R F T E0 K p U hu
 obtain ⟨hu,hk⟩:=msd.mp hu
 have hA:=(L40a_m41 hn hs).1
 have hB:=L40a_m238 hA
 have hAB:A=B+1:=L40a_m216 hA
 have hc:U.card=A∨U.card=B:=by
  rcases mu.mp hu with h|h
  ·exact Or.inl (mc.mp (msd.mp h).1).2
  exact Or.inr (mc.mp (msd.mp h).1).2
 have hmem (p:Block n→Prop) (dec:DecidablePred p) (h:p U):
   U∈@Finset.filter (Block n) p dec T:=
  (@mf (Block n) p dec T U).mpr ⟨hu,h⟩
 have hf:2≤(pairs U∩F).card:=by
  by_contra h
  have h1:(pairs U∩F).card≤1:=Nat.le_of_lt_succ (lt_of_not_ge h)
  have he:=(L40a_m106 U F A B hAB hB hc (Or.inl h1)).2
  apply hk
  unfold K L40a_m221
  apply hmem
  exact ⟨he,Or.inl h1⟩
 refine ⟨hc,hf,?_,?_,?_⟩
 ·intro D hd hs
  rcases mu.mp hu with h|h
  ·obtain ⟨ha,he⟩:=msd.mp h
   have ha':=(mc.mp ha).2
   have ht:D.card≤U.card:=by
    rcases mu.mp hd with h|h
    ·rw[(hH.2.1 _ h).1,ha']
    have:=hp2 D h
    omega
   have h':=esc hs ht
   subst D
   rcases mu.mp hd with h|h
   ·exact he h
   have:=hp2 _ h
   omega
  obtain ⟨hb,he⟩:=msd.mp h
  obtain ⟨hr,hb'⟩:=mc.mp hb
  rcases mu.mp hd with h|h
  ·obtain ⟨a,ha⟩:=card_pos.mp (lt_of_lt_of_le (by decide:0<4) (hB.trans (L40a_m247 hc).1))
   have hh:a∈unionV H:=mbu.mpr ⟨D,h,hs ha⟩
   exact (msd.mp (hr ha)).2 hh
  have ht:D.card≤U.card:=(hp2 D h).trans hb'.symm.le
  have h':=esc hs ht
  subst D
  exact he h
 ·rintro ha D hd ⟨hb,hdu⟩ he
  have h1:=(L40a_m106 U F A B hAB hB hc
   (Or.inr ⟨ha,D,hb,he⟩)).2
  apply hk
  unfold K L40a_m221
  apply hmem
  exact ⟨h1,Or.inr ⟨ha,D,mf.mpr ⟨hd,hb⟩,hdu,he⟩⟩
 have ht:=L40a_m158 hn hs q h hq hh U.card (L40a_m247 hc).2 U rfl F ∅ (by simp)
 simp only[Finset.union_empty,sdiff_empty] at ht
 exact ht
lemma L40a_m207
  (H P:Fam n) (hH:regular n A H)
  (hp:P.card≤ n) (hp1:disj P) (hp2:∀U∈P,U.card≤A-1) (hp3:admissS H P)
  (q h:ℝ) (hq:0≤ q) (hq':q≤(L n)^10*powN n (-x))
  (hh:|h|≤(L n)^10/n):
  let B:=A-1
  let R:=leftV H
  let F:=inside (H∪P)
  let T:=L40a_m222 A B H P R
  let E0:=L40a_m219 B F
  let K:=L40a_m221 A T F (P.filter fun U=>U.card=B) E0
  let p:=L40a_m218 n B q h
  (∑U∈T\K,allOn p (E0 U))≤ eps n/800:=by
 intro B R F T E0 K p
 let W:=powN n (1/1000000)
 let f:=fun U=> allOn p (E0 U)
 let g:=fun U:Block n=>U.card=A
 have hA:=(L40a_m41 hn hs).1
 have hB:B<A:=lt_of_le_of_ne (Nat.sub_le A 1) (L40a_m217 hA).symm
 have hJ:=L40a_m206 hn hs H P hH hp hp1 hp2 hp3 q h hq hq' hh
 have ht (s:ℕ) (hs0:B≤ s) (hs1:s≤A) (J:Fam n) (hj:J⊆T\K)
   (hc:∀Z∈J,Z.card=s) (a:ℝ) (ha:a=if s=B then q else 1):
   (∑Z∈J,f Z)≤W^16*(a*nu n s/(n:ℝ)^2)+H.card*(W^19*(a/n))+
    P.card*(if s=A then W^20/(n:ℝ)^2 else W^19*(a/n)):=by
  have ha0:0≤ a:=by rw[ha]; split<;> positivity
  have ha':s=A→ a=1:=by intro h; rw[ha,if_neg (ne_of_eq_of_ne h hB.ne')]
  apply L40a_m204 hn hs H P hH hp hp1 hp2 hp3 s hs0 hs1 J a ha0 ha' f
  intro Z hz
  obtain ⟨_,h1,h₂,h3,h4,h5⟩:=hJ Z (hj hz)
  refine ⟨hc Z hz,h1,h₂,fun h=> h3 ((hc Z hz).trans h),h4,?_⟩
  rw[ha,←hc Z hz]
  exact h5
 have h1:=ht A hB.le le_rfl ((T\K).filter g) (fsb _ _)
  (fun Z hz=>(mf.mp hz).2) 1 (by rw[if_neg (L40a_m217 hA)])
 have h₂:=ht B le_rfl hB.le ((T\K).filter fun Z=>¬g Z) (fsb _ _)
  (fun Z hz=>((hJ Z (mf.mp hz).1).1.resolve_left (mf.mp hz).2))
  q (by rw[if_pos rfl])
 rw[if_pos rfl] at h1
 rw[if_neg (L40a_m217 hA).symm] at h₂
 rw[←sfaf (T\K) g]
 exact (add_le_add h1 h₂).trans (L40a_m205 hn hs q hq hq' H P hH hp)
end
end
open Finset Real in
open Finset renaming mem_filter → mf, mem_powersetCard → mc, mem_union → mu, mem_sdiff → msd, mem_inter → mi, card_le_card → clc, sum_le_sum → sls, card_powersetCard → cpc, filter_subset → fsb, mem_biUnion → mbu, sum_filter_add_sum_filter_not → sfaf, eq_of_subset_of_card_le → esc in
theorem L40a (hn : cutoff ≤ n) (h : Sparse n A x) (avd : NoHits)
    (u : ThinSetup n A k H j r) : PlantedPhi A x H k j r := by
 have hs:=h
 apply L40a_m174 hn hs avd u
 intro q h hq hq' hh C i hi Q hQ P B R V F lpart rpart T E0 K p X Y contained share S Reg G W η row third
 obtain ⟨hp,hp2,hpd,hpa⟩:=L40a_m45 u i.2 (Or.inr ⟨i,hi,rfl⟩)
 obtain ⟨hqcard,hq2,hqd,_⟩:=L40a_m45 u Q hQ
 constructor
 ·intro hQ'
  have he:=L40a_m207 hn hs H P u.ht.1 hp hpd hp2 hpa q h hq hq' hh
  unfold K E0 T lpart rpart F L40a_m220 L40a_m233
  rw[hQ']
  simpa using he
 have hA:=(L40a_m41 hn hs).1
 have hB:4≤B:=Nat.sub_le_sub_right hA 1
 have hAB:A=B+1:=L40a_m216 hA
 have hw:10000≤W:=(L40a_m42 hn).1
 have hw1:=L40a_m215 hw
 have hη:0<η:=(L40a_m86 hn hs q hq hq').1
 have hU (U:Block n) (hu:U∈K):U.card=A∨U.card=B:=L40a_m224 (mf.mp hu).1
 have hstar (U) (hu:U∈K) (hf:¬Reg U):U.card=A∧
   ∃Z∈lpart∪rpart,Z.card=B∧Z⊆U∧pairs Z⊆F:=by
  obtain ⟨ha,Z,hz,hs,he⟩:=(mf.mp hu).2.2.resolve_left hf
  refine ⟨ha,Z,hz,?_,hs,by rw[←he]; exact inter_subset_right⟩
  rcases mu.mp hz with hz | hz<;> exact (mf.mp hz).2.1
 have hreg (Z U) (hz:Z∈K) (hf:¬Reg Z) (hu:Reg U):
   ((pairs Z\F)∩E0 U).card≤2:=by
  obtain ⟨ha,X,hx,hb,hs,he⟩:=hstar Z hz hf
  have ht:(pairs Z\F)∩E0 U⊆(pairs Z\F)∩pairs U:=by
   intro e h
   obtain ⟨h1,h₂⟩:=mi.mp h
   exact mi.mpr ⟨h1,L40a_m169 U B hB F e h₂
    (mc.mp (msd.mp h1).1).2⟩
  exact (clc ht).trans ((L40a_m177 X Z U F hs (by omega) he).trans
   (L40a_m178 X U F he hu))
 constructor
 ·intro U hu hf
  obtain ⟨ha,Z,hz,hb,hs',he⟩:=hstar U hu hf
  have h1:E0 U=pairs U\F:=by
   unfold E0 L40a_m219
   rw[if_neg (ne_of_eq_of_ne ha (L40a_m217 hA)),Finset.union_empty]
  refine le_trans ?_ (L40a_m225
   (L40a_m228 hw1 (by decide:10≤60)) hη.le)
  refine L40a_m181 hn hs H P Q hpd hqd q h hq hq' hh (E0 U)
   (K.filter (G U)) (fsb _ _) ?_ ?_
  ·have h:((E0 U).card:ℝ)≤2*W:=L40a_m182 hn hs F U ha.le
   linarith only[h,hw]
  intro V hv
  obtain ⟨hv,hne,had,_⟩:=mf.mp hv
  refine ⟨had,(L40a_m168 V U B hB F hne.symm).1,?_⟩
  by_cases hr:Reg V
  ·have h₂:((pairs V\F)∩E0 U).card≤2:=by
    have ht:(pairs V\F)∩E0 U⊆(pairs U\F)∩E0 V:=by
     rw[h1]
     intro e he'
     obtain ⟨h1,h₂⟩:=mi.mp he'
     exact mi.mpr ⟨h₂,mu.mpr (Or.inl h1)⟩
    exact (clc ht).trans (hreg U V hu hf hr)
   exact ⟨(Nat.mul_le_mul_left 4 h₂).trans (by omega),fun _=> h₂⟩
  obtain ⟨ha',Z',hz',hb',hs'',he'⟩:=hstar V hv hr
  have ht:=L40a_m180 Z' Z V U F B hs'' hs' hb' hb (ha'.trans hAB) (ha.trans hAB) he'
   hne.symm (L40a_m179 P Q hpd hqd B Z' Z hz' hz)
  have hh:(pairs V\F)∩E0 U⊆(pairs V\F)∩pairs U:=by
   rw[h1]
   exact fun _ h=> mi.mpr
    ⟨(mi.mp h).1,(msd.mp (mi.mp h).2).1⟩
  have:=clc hh
  exact ⟨(Nat.mul_le_mul_left 4 this).trans ht,fun h=>(hr h).elim⟩
 intro U V hS
 have hx (U) (hu:U∈X):U.card=A∧Reg U:=by
  obtain ⟨ha,hf⟩:=mf.mp hu
  refine ⟨(mc.mp ha).2,?_⟩
  unfold Reg
  rw[disjoint_iff_inter_eq_empty.mp hf]
  simp
 have hy (U) (hu:U∈Y):U.card=B∧Reg U:=by
  obtain ⟨ha,hf⟩:=mf.mp hu
  refine ⟨(mc.mp ha).2,?_⟩
  unfold Reg
  rw[disjoint_iff_inter_eq_empty.mp hf]
  simp
 have h0:Reg U∧Reg V∧U.card≤A∧V.card≤A∧
   ((U.card=A∧V⊆U)∨(V.card=A∧U⊆V)∨
    (U.card=B∧V.card=B∧(U∩V).card≤2)):=by
  rcases hS with ⟨hu,hv,ht⟩ | ⟨hv,hu,ht⟩ | ⟨hu,hv,ht⟩
  ·obtain ⟨ha,h1⟩:=hx _ hu
   obtain ⟨hb,h₂⟩:=hy _ hv
   exact ⟨h1,h₂,ha.le,hb.le.trans (Nat.sub_le A 1),Or.inl ⟨ha,ht⟩⟩
  ·obtain ⟨ha,h1⟩:=hx _ hv
   obtain ⟨hb,h₂⟩:=hy _ hu
   exact ⟨h₂,h1,hb.le.trans (Nat.sub_le A 1),ha.le,Or.inr (Or.inl ⟨ha,ht⟩)⟩
  obtain ⟨ha,h1⟩:=hy _ hu
  obtain ⟨hb,h₂⟩:=hy _ hv
  exact ⟨h1,h₂,ha.le.trans (Nat.sub_le A 1),hb.le.trans (Nat.sub_le A 1),Or.inr (Or.inr
   ⟨ha,hb,L40a_m178 U V (pairs U) (fun _ h=> h) ht.le⟩)⟩
 obtain ⟨hr,hr',hu,hv,h0⟩:=h0
 let D:=E0 U∪E0 V
 let J:=K.filter (fun Z=>Z≠U∧Z≠V∧¬Disjoint (E0 Z) D)
 let f:=fun Z=> allOn p (E0 Z\D)
 have h1:(∑Z∈J with Reg Z,f Z)≤W^25/n+W*q:=by
  apply L40a_m183 hn hs q h hq hq' hh U V F _ h0
  intro Z hz
  obtain ⟨hz,hf⟩:=mf.mp hz
  obtain ⟨hz,hz'⟩:=mf.mp hz
  exact ⟨hU Z hz,hf,hz'⟩
 have h₂:(∑Z∈J with ¬Reg Z,f Z)≤W^10*η:=by
  refine L40a_m181 hn hs H P Q hpd hqd q h hq hq' hh D _ ?_ ?_ ?_
  ·exact fun _ h=>(mf.mp (mf.mp h).1).1
  ·have h3:(D.card:ℝ)≤((E0 U).card:ℝ)+(E0 V).card:=by
    exact_mod_cast card_union_le (E0 U) (E0 V)
   have h4:((E0 U).card:ℝ)≤2*W:=L40a_m182 hn hs F U hu
   have h5:((E0 V).card:ℝ)≤2*W:=L40a_m182 hn hs F V hv
   linarith only[h3,h4,h5]
  intro Z hz
  obtain ⟨hz,hf⟩:=mf.mp hz
  obtain ⟨hz,hzne,hzne',had⟩:=mf.mp hz
  refine ⟨fun h=> had h.symm,fun h h'=>?_,?_,fun h=>(hf h).elim⟩
  ·exact (mu.mp h').elim ((L40a_m168 Z U B hB F hzne).1 h)
    ((L40a_m168 Z V B hB F hzne').1 h)
  unfold D
  rw[inter_union_distrib_left]
  have h3:=card_union_le ((pairs Z\F)∩E0 U) ((pairs Z\F)∩E0 V)
  have h4:=hreg Z U hz hf hr
  have h5:=hreg Z V hz hf hr'
  refine (Nat.mul_le_mul_left 4 h3).trans ?_
  omega
 change (∑Z∈J,f Z)≤_
 rw[←sfaf J Reg]
 exact (add_le_add h1 h₂).trans (L40a_m184 hn hs q hq hq')

open OMA.R_erdos_1156_R3_H2_R1 (trialRecords)

def trialView (A k : ℕ) (H : Fam n) (j : ℕ) (r : Profile) :=
  let T := sparseTrial A k H j r
  let transform := fun (P Q : Fam n) (q h : ℝ) =>
    let B := A-1
    let R := leftV H
    let V := nu R.card B
    let xi := h/2-q*V*d B/d n
    let cnt := num (P ∪ Q) (fun U => U.card = B ∧ U ⊆ R)
    let safe := num P (fun U => U.card = B) + num Q (fun U => U.card = B) - 2*bigJ B P Q
    let f := ((inside (H ∪ (P ∪ Q))).card : ℝ)
    let a := -nu n A + q*(A*nu n A-V) + xi*f + d n*xi^2/2 + q^2*V/2 -
      q*cnt - safe*n/pwr B
    let v := forcePhi A H (P ∪ Q) R q h
    (v, a)
  (T.C, transform, T.raw (∅, ∅), T.norm, T.near, T.farCost, T.nearCost)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma trialMember (n A k : ℕ) (H : Fam n) :
    ∀ z ∈ Classical.choose (trialRecords n A k H),
    Catalog n ∧ PoissonLaw n A ∧ ∃ j r,
      (Base n k ∧ typical n A H ∧ (fibers A H).Nonempty ∧ j ∈ maxSet H ∧
      thinT n ≤ value A k H j ∧ value A k H j = sparseD A k H ∧
      ((H.card - j : ℕ) : ℝ) ≤ 2*nu n A * powN n (-1/750) ∧
      ProfileOK n (n-A*j) (k-j) (A-1) r) ∧
      z = trialView A k H j r := by
  intro z hz
  exact ((Classical.choose_spec (trialRecords n A k H)).2 z).mp hz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem sparseStep : OMA.R_erdos_1156_R3_H2_R1.H2 := by
  intro n A x hn logN center ha hx lo hi
  have h : Sparse n A x := ⟨ha, hx, lo, hi⟩
  intro budget δ k H z hz
  obtain ⟨cat, law, j, r, ⟨hk, ht, he, hj, high, best, unused, profile⟩, hrec⟩ :=
    trialMember n A k H z hz
  have u : ThinSetup n A k H j r := ⟨hk, ht, he, hj, high, best, unused, profile⟩
  subst z
  exact L40a hn h L30b u

end
end OMA.S_erdos_1156
theorem OMA.solution : OMA.R_erdos_1156_R3_H2_R1.H2 := OMA.S_erdos_1156.sparseStep
