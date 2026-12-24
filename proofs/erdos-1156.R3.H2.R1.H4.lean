import OMAReductions.R_erdos_1156_R3_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-1156.R2.H2.R1.H4.lean (via LTS Wiki)
-- This step has word for word the same statement as step erdos-1156.R2.H2.R1.H4,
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
def num {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
  ((s.filter P).card : ℝ)
def mass {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
  num s P / s.card
def av {α : Type} (s : Finset α) (Z : α → ℝ) : ℝ :=
  (∑ a ∈ s, Z a) / s.card
def fiber {β : Type} (Y : Graph n → β) (b : β) :=
  Finset.univ.filter fun G => Y G = b
theorem L7 {α : Type} (s : Finset α) (P : α → Prop) :
    num s P = ∑ x ∈ s, if P x then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp [num]
theorem L9 {α : Type} {s : Finset α} (hs : s.Nonempty)
    (P : α → Prop) (Z : α → ℝ) (δ : ℝ)
    (hz : ∀ x ∈ s, P x → Z x = 0)
    (hp : 0 < av s Z)
    (hm : av s (fun x => (Z x)^2) ≤ (1+δ)*(av s Z)^2) :
    mass s P ≤ δ := by
  let m := av s Z
  have hc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have ha : (∑ x ∈ s, Z x) = m * s.card := (div_eq_iff hc.ne').mp rfl
  have hb : (∑ x ∈ s, (Z x)^2) ≤ (1+δ)*m^2*s.card := (div_le_iff₀ hc).mp hm
  have hi : (∑ x ∈ s, (if P x then (1 : ℝ) else 0) * m^2) ≤
      ∑ x ∈ s, ((Z x)^2 - (2*m)*Z x + m^2) := by
    apply Finset.sum_le_sum
    intro x hx
    by_cases h : P x
    · simp [h, hz x hx h]
    simp only [if_neg h, zero_mul]
    nlinarith [sq_nonneg (Z x - m)]
  rw [← Finset.sum_mul, ← L7, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ha, Finset.sum_const, nsmul_eq_mul] at hi
  apply (div_le_iff₀ hc).mpr
  apply le_of_mul_le_mul_right _ (by exact pow_pos hp 2 : 0 < m^2)
  linarith only [hi, hb]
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
def Trial.Valid (T : Trial n) (s : Finset (Graph n)) (k : ℕ) : Prop :=
  ∀ G ∈ s, k < chi G → T.Z G = 0
def Trial.ScaleOK (T : Trial n) : Prop :=
  0 < T.norm ∧ 0 ≤ T.loss ∧ 0 ≤ T.cap ∧ T.loss * T.cap ≤ eps n * T.norm ∧
  (∀ i ∈ T.C, 0 ≤ T.raw i) ∧ (1-eps n)*T.norm ≤ ∑ i ∈ T.C, T.raw i ∧
  (∑ i ∈ T.C, T.raw i) ≤ T.norm
def Trial.First (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, (1-eps n)*T.raw i ≤ av s (T.term i)
def Trial.Far (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, ∀ j ∈ T.C, ¬ T.near i j →
    av s (fun G => T.term i G * T.term j G) ≤
      (1+eps n) * (T.raw i * T.raw j * T.farCost i j)
def Trial.Close (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, ∀ j ∈ T.C, T.near i j →
    av s (fun G => T.term i G * T.term j G) ≤ T.raw i * T.loss * T.nearCost i j
def Trial.FarSum (T : Trial n) : Prop :=
  (∑ i ∈ T.C, ∑ j ∈ T.C with ¬ T.near i j, T.raw i * T.raw j * T.farCost i j)
    ≤ (1+eps n)*T.norm^2
def Trial.CloseSum (T : Trial n) : Prop :=
  ∀ i ∈ T.C, (∑ j ∈ T.C with T.near i j, T.nearCost i j) ≤ T.cap
theorem L26 (T : Trial n) (s : Finset (Graph n)) (hs : T.ScaleOK) (hf : T.First s) :
    (1-eps n)^2*T.norm ≤ av s T.Z := by
  have he : 0 ≤ 1-eps n := by
    unfold eps
    linarith [show err n ≤ 1/100 from min_le_left _ _]
  have h := Finset.sum_le_sum hf
  unfold av at h ⊢
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm] at h
  rw [sq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs.2.2.2.2.2.1 he).trans h
theorem L27 (T : Trial n) (s : Finset (Graph n))
    (ha : T.Far s) (hp : T.FarSum) :
    (∑ i ∈ T.C, ∑ j ∈ T.C with ¬ T.near i j,
      av s (fun G => T.term i G * T.term j G)) ≤ (1+eps n)^2*T.norm^2 := by
  have he : 0 ≤ 1+eps n := by unfold eps; linarith [L11 n]
  rw [sq, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp he)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  exact ha i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
theorem L28 (T : Trial n) (s : Finset (Graph n)) (hs : T.ScaleOK)
    (ha : T.Close s) (hp : T.CloseSum) :
    (∑ i ∈ T.C, ∑ j ∈ T.C with T.near i j,
      av s (fun G => T.term i G * T.term j G)) ≤ eps n*T.norm^2 := by
  obtain ⟨ht,hl,hc,hb,hr,_,hu⟩ := hs
  calc
    _ ≤ ∑ i ∈ T.C, T.raw i * T.loss * T.cap := by
      apply Finset.sum_le_sum
      intro i hi
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp i hi) (mul_nonneg (hr i hi) hl))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      exact ha i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
    _ = (∑ i ∈ T.C, T.raw i) * (T.loss * T.cap) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
    _ ≤ T.norm * (eps n * T.norm) := mul_le_mul hu hb (mul_nonneg hl hc) ht.le
    _ = _ := by ring
theorem L29 (T : Trial n) (s : Finset (Graph n)) (hs : T.ScaleOK)
    (ha : T.Far s) (hp : T.FarSum) (hb : T.Close s) (hq : T.CloseSum) :
    av s (fun G => (T.Z G)^2) ≤ ((1+eps n)^2+eps n)*T.norm^2 := by
  have h := add_le_add (L28 T s hs hb hq) (L27 T s ha hp)
  rw [← Finset.sum_add_distrib] at h
  simp only [Finset.sum_filter_add_sum_filter_not] at h
  rw [add_comm ((1+eps n)^2), add_mul]
  refine le_trans (le_of_eq ?_) h
  simp only [av, Trial.Z, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm (s := s)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  simp only [mul_comm]
theorem L30 (T : Trial n) (s : Finset (Graph n)) (hne : s.Nonempty)
    (P : Graph n → Prop) (hv : ∀ G ∈ s, P G → T.Z G = 0)
    (hs : T.ScaleOK) (hf : T.First s) (ha : T.Far s) (hp : T.FarSum)
    (hb : T.Close s) (hq : T.CloseSum) : mass s P ≤ err n / 2 := by
  have h := L26 T s hs hf
  have hm := L29 T s hs ha hp hb hq
  have he : 0 ≤ eps n := div_nonneg (L11 n) (by norm_num)
  have hu : eps n ≤ 1/10000 := by
    unfold eps
    linarith [show err n ≤ 1/100 from min_le_left _ _]
  have hq' : (1+eps n)^2+eps n ≤ (1+err n/2)*((1-eps n)^2)^2 := by
    have h1 : 1-4*eps n ≤ ((1-eps n)^2)^2 := by
      nlinarith [sq_nonneg (((1-eps n)^2)-1)]
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith [L11 n] : 0 ≤ 1+err n/2)
    have h3 : err n = 100*eps n := by unfold eps; ring
    rw [h3] at h2 ⊢
    nlinarith
  have ht := hs.1
  have hh : 0 < (1-eps n)^2*T.norm :=
    mul_pos (pow_pos (by linarith) _) ht
  apply L9 hne P T.Z _ hv (hh.trans_le h)
  refine hm.trans ((mul_le_mul_of_nonneg_right hq' (sq_nonneg T.norm)).trans ?_)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le h _) (by linarith [L11 n])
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
def samples (n A : ℕ) := ⌊2*nu n A⌋₊
variable {A b k : ℕ} {x y : ℝ}
theorem L36_aux0 {m : ℕ} (hm : 2^100 ≤ m) (hn : 2^m ≤ n) :
    1 < (n : ℝ) ∧ 10^25 ≤ Real.log n := by
  have hl : (2 : ℝ)^m ≤ n := by exact_mod_cast hn
  have hp : (1 : ℝ) < n := by
    have he := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      ((by norm_num : 1 ≤ (2^100 : ℕ)).trans hm)).trans hl
    rw [pow_one] at he
    linarith only [he]
  refine ⟨hp, ?_⟩
  have he := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at he
  have hu : (2 : ℝ)^100 ≤ m := by exact_mod_cast hm
  nlinarith only [he,hu, Real.log_two_gt_d9]
theorem L36_aux1 (hn : cutoff ≤ n) :
    1 < (n : ℝ) ∧ 10^25 ≤ Real.log n := by
  let f := fun a : ℕ => 2^a
  have inc (i : ℕ) : 10000 ≤ f^[i] 10000 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Nat.lt_two_pow_self.le)
  have hb : 2^100 ≤ f^[4] 10000 := by
    rw [show (4 : ℕ) = Nat.succ 3 by rfl, Function.iterate_succ_apply']
    exact Nat.pow_le_pow_right (by decide) ((by decide : 100 ≤ 10000).trans (inc 3))
  have hf : f^[5] 10000 = f (f^[4] 10000) := Function.iterate_succ_apply' f 4 10000
  rw [show cutoff = f (f^[4] 10000) from hf] at hn
  exact L36_aux0 hb hn
theorem L36_aux2 (hn : cutoff ≤ n) :
    10^25 ≤ L n ∧ L n ≤ 2 * Real.log n ∧
    Real.log (L n) ≤ L n / 10000 ∧
    1999/1000 * L n ≤ g n ∧ g n ≤ 2 * L n := by
  have hl := (L36_aux1 hn).2
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have e : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ (by linarith only [h2])
  have ha : 10^25 ≤ L n := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.log 2 by linarith only [h2])
    linarith only [hl,e,h3]
  have hb : L n ≤ 2 * Real.log n := by
    nlinarith only [ha,e,h2]
  have hp : 0 < L n := by linarith only [ha]
  have hd := Real.log_le_self (show 0 ≤ L n / 100000 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at hd
  have he : Real.log (L n) ≤ L n / 10000 := by
    linarith only [hd,ha,Real.log_le_self (by norm_num : (0 : ℝ) ≤ 100000)]
  have hf : 2 * Real.log (L n) / Real.log 2 ≤ L n / 2000 := by
    apply (div_le_iff₀ (by linarith only [h2] : 0 < Real.log 2)).mpr
    nlinarith only [he,h2,ha]
  have hg : 0 ≤ 2 * Real.log (L n) / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [ha])))
      (by linarith only [h2])
  refine ⟨ha,hb,he,?_⟩
  unfold g
  constructor <;> linarith only [ha,hf,hg]
theorem L36_aux3 (hn : cutoff ≤ n) :
    1000000 * Real.log n ≤ powN n (1/10000) := by
  obtain ⟨hp,hl⟩ := L36_aux1 hn
  unfold powN
  rw [Real.rpow_def_of_pos (by linarith only [hp] : (0 : ℝ) < n),
    show Real.log n * (1/10000) = Real.log n / 20000 + Real.log n / 20000 by ring,
    Real.exp_add]
  have he := Real.add_one_le_exp (Real.log n / 20000)
  nlinarith only [hl,he,sq_nonneg (Real.exp (Real.log n / 20000) - 10^11)]
theorem L36_aux4 (hn : cutoff ≤ n) (h : Sparse n A x) :
    0 < A ∧ A ≤ n ∧ (A : ℝ) ≤ 5 * Real.log n ∧
    2 * samples n A * (A : ℝ) * A ≤ n := by
  obtain ⟨hp,hl⟩ := L36_aux1 hn
  obtain ⟨ha,hb,_,hg,hu⟩ := L36_aux2 hn
  have hn1 := hp.le
  have hn0 : (0 : ℝ) < n := by linarith only [hp]
  have hlo := (abs_le.mp h.1).1
  have hhi := (abs_le.mp h.1).2
  have ha1 : 0 < (A : ℝ) := by linarith only [ha,hg,hlo]
  have ha2 : (A : ℝ) ≤ 5 * Real.log n := by linarith only [hb,hu,hhi,hl]
  have ht := L36_aux3 hn
  have hA : (A : ℝ) ≤ (n : ℝ) ^ (1/10000 : ℝ) := by
    unfold powN at ht
    linarith only [ht,hl,ha2]
  have hm : 4 ≤ (n : ℝ) ^ (1/10000 : ℝ) := by
    unfold powN at ht
    linarith only [ht,hl]
  have hAn : (A : ℝ) ≤ n := by
    refine hA.trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1
      (by norm_num : (1/10000 : ℝ) ≤ 1)
  refine ⟨Nat.cast_pos.mp ha1, Nat.cast_le.mp hAn, ha2, ?_⟩
  have hs : (samples n A : ℝ) ≤ 2 * (n : ℝ) ^ x := by
    unfold samples
    rw [h.2.1]
    exact Nat.floor_le (by unfold powN; positivity)
  calc
    _ ≤ (n : ℝ) ^ (1/10000 : ℝ) * (n : ℝ) ^ x *
          (n : ℝ) ^ (1/10000 : ℝ) * (n : ℝ) ^ (1/10000 : ℝ) := by
      have hi := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hn0.le x)
      have hj : 2 * (samples n A : ℝ) ≤ (n : ℝ) ^ (1/10000 : ℝ) * (n : ℝ) ^ x := by
        linarith only [hs,hi]
      exact mul_le_mul (mul_le_mul hj hA ha1.le (by positivity)) hA ha1.le (by positivity)
    _ ≤ n := by
      rw [← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1
        (show (1/10000 : ℝ)+x+1/10000+1/10000 ≤ 1 by linarith only [h.2.2.2])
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
theorem L38_aux1 {a : ℕ} (ha : 0 < a) :
    (a : ℝ) * Real.log a - a ≤ Real.log (a.factorial : ℝ) ∧
    Real.log (a.factorial : ℝ) ≤ a * Real.log a - a + 1 + Real.log a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases hz : a = 0
    · subst a
      norm_num
    have hp : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
    have hp' : 0 < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hs : 0 < (a : ℝ)+1 := by positivity
    have h₁ := Real.log_le_sub_one_of_pos (show 0 < ((a : ℝ)+1)/a by positivity)
    have h₂ := Real.log_le_sub_one_of_pos (show 0 < (a : ℝ)/(a+1 : ℝ) by positivity)
    rw [Real.log_div hs.ne' hp.ne'] at h₁
    rw [Real.log_div hp.ne' hs.ne'] at h₂
    have h₃ := mul_le_mul_of_nonneg_right h₁ hp.le
    have h₄ := mul_le_mul_of_nonneg_right h₂ hs.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at h₃
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hs.ne'] at h₄
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul hs.ne' hp'.ne']
    obtain ⟨ih₁,ih₂⟩ := ih (by omega)
    constructor <;> linarith only [ih₁,ih₂,h₃,h₄]
theorem L38_aux2 (hn : cutoff ≤ n) (h : Sparse n A x) :
    199/100 * L n ≤ (A : ℝ) ∧ (A : ℝ) ≤ 201/100 * L n ∧
    Real.log n = L n * Real.log 2 ∧
    (A : ℝ) / 1000 ≥ Real.log A + 1 ∧
    |Real.log A - Real.log (L n) - Real.log 2| ≤ 1/100 := by
  obtain ⟨hl,_,hll,hg,hg'⟩ := L36_aux2 hn
  obtain ⟨h₁,h₂⟩ := abs_le.mp h.1
  have hm : 199/100 * L n ≤ (A : ℝ) := by linarith only [hl,hg,h₁]
  have hu : (A : ℝ) ≤ 201/100 * L n := by linarith only [hl,hg',h₂]
  have hp : 0 < (A : ℝ) := by linarith only [hm,hl]
  have hq : 0 < L n := by linarith only [hl]
  have ha := Real.log_le_sub_one_of_pos (show 0 < (A : ℝ)/(L n * 2) by positivity)
  have hb := Real.log_le_sub_one_of_pos (show 0 < L n * 2/A by positivity)
  rw [Real.log_div hp.ne' (by positivity),Real.log_mul hq.ne' (by norm_num)] at ha
  rw [Real.log_div (by positivity) hp.ne',Real.log_mul hq.ne' (by norm_num)] at hb
  have hc : (A : ℝ)/(L n * 2) ≤ 101/100 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hu,hl])
  have hd : L n * 2/A ≤ 101/100 :=
    (div_le_iff₀ hp).mpr (by linarith only [hm,hl])
  refine ⟨hm,hu,(div_mul_cancel₀ _ (by linarith only [Real.log_two_gt_d9] :
    Real.log 2 ≠ 0)).symm,?_,?_⟩
  · linarith only [ha,hc,hll,hl,hm,Real.log_two_lt_d9]
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd]
theorem L38_aux3 (hn : cutoff ≤ n) (h : Sparse n A x) :
    (A : ℝ) * (Real.log n - 1/100) ≤ Real.log (n.descFactorial A : ℝ) ∧
    Real.log (n.descFactorial A : ℝ) ≤ (A : ℝ) * Real.log n := by
  obtain ⟨hp,hl⟩ := L36_aux1 hn
  obtain ⟨ha,han,hb,_⟩ := L36_aux4 hn h
  have hp' : (0 : ℝ) < n := by linarith only [hp]
  have hs : 1000000 * Real.log n ≤ (n : ℝ) :=
    (L36_aux3 hn).trans (by simpa only [powN,Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hp.le (by norm_num : (1/10000 : ℝ) ≤ 1))
  have hq : 0 < ((n+1-A : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (n : ℝ) / ((n+1-A : ℕ) : ℝ) ≤ 101/100 := by
    apply (div_le_iff₀ hq).mpr
    rw [Nat.cast_sub (by omega), Nat.cast_succ]
    linarith only [hs,hb,hl]
  have hu := Real.log_le_sub_one_of_pos (div_pos hp' hq)
  rw [Real.log_div hp'.ne' hq.ne'] at hu
  have hu' := mul_le_mul_of_nonneg_left
    (show Real.log n - 1/100 ≤ Real.log ((n+1-A : ℕ) : ℝ) by linarith only [hu,he])
    (Nat.cast_nonneg A)
  have ha' : ((n+1-A : ℕ) : ℝ)^A ≤ (n.descFactorial A : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial n A
  have hb' : (n.descFactorial A : ℝ) ≤ (n : ℝ)^A := by
    exact_mod_cast Nat.descFactorial_le_pow n A
  have hc := Real.log_le_log (pow_pos hq _) ha'
  have hd := Real.log_le_log (lt_of_lt_of_le (pow_pos hq _) ha') hb'
  rw [Real.log_pow] at hc hd
  exact ⟨hu'.trans hc,hd⟩
set_option maxHeartbeats 800000 in
theorem L38_aux4 (hn : cutoff ≤ n) (h : Sparse n A x) :
    26/10 ≤ (A : ℝ) - g n ∧ (A : ℝ) - g n ≤ 36/10 := by
  obtain ⟨hn1,_⟩ := L36_aux1 hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  obtain ⟨ha,han,_,_⟩ := L36_aux4 hn h
  obtain ⟨ha₁,ha₂,hL,ha₃,ha₄⟩ := L38_aux2 hn h
  have hp := (Nat.cast_pos.mpr ha : (0 : ℝ) < A)
  have hl := (L36_aux2 hn).1
  have hl' : 0 < L n := by linarith only [hl]
  have h₂ := Real.log_two_gt_d9
  have h₃ := Real.log_two_lt_d9
  have hm : 24/100 * A * Real.log 2 ≤ x * Real.log n ∧
      x * Real.log n ≤ 51/100 * A * Real.log 2 := by
    rw [hL, ← mul_assoc]
    have hx := mul_le_mul_of_nonneg_right h.2.2.1 hl'.le
    have hy := mul_le_mul_of_nonneg_right h.2.2.2 hl'.le
    constructor <;> apply mul_le_mul_of_nonneg_right _ (by linarith only [h₂] : 0 ≤ Real.log 2)
      <;> linarith only [hx,hy,ha₁,ha₂,hl]
  have hch : 0 < (n.choose A : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos han)
  have hf : 0 < (A.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd : Real.log (n.descFactorial A : ℝ) =
      Real.log (A.factorial : ℝ) + Real.log (n.choose A : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,Real.log_mul hf.ne' hch.ne']
  have he := congrArg Real.log h.2.1
  unfold nu powN d at he
  rw [Real.log_mul hch.ne' (by positivity),Real.log_rpow (by norm_num),
    Real.log_rpow hn0,Nat.cast_choose_two] at he
  have hg : g n * Real.log 2 = 2 * Real.log n - 2 * Real.log (L n) - 2 * Real.log 2 := by
    unfold g
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by linarith only [h₂]),mul_assoc,← hL]
  obtain ⟨hfl,hfu⟩ := L38_aux1 ha
  obtain ⟨hdl,hdu⟩ := L38_aux3 hn h
  have hlg := mul_le_mul_of_nonneg_left (abs_le.mp ha₄).1 hp.le
  have hug := mul_le_mul_of_nonneg_left (abs_le.mp ha₄).2 hp.le
  have hhg := congrArg (fun r : ℝ => (A : ℝ) * r) hg
  have hlt := mul_le_mul_of_nonneg_left h₂.le hp.le
  have hut := mul_le_mul_of_nonneg_left h₃.le hp.le
  constructor <;> apply le_of_mul_le_mul_right _ (show 0 < (A : ℝ) * Real.log 2 from
    mul_pos hp (by linarith only [h₂]))
  · linarith only [hm.2,hd,he,hfu,hdl,hug,hhg,hut,ha₃,hp]
  · linarith only [hm.1,hd,he,hfl,hdu,hlg,hhg,hlt,hp]
theorem L38_aux5 (hn : cutoff ≤ n) (h : Sparse n A x)
    {j : ℕ} (hj : j ≤ samples n A) :
    1000000 * (L n)^2 * ((j : ℝ)+1) ≤ n := by
  obtain ⟨hp,hl⟩ := L36_aux1 hn
  have hp' : (0 : ℝ) < n := by linarith only [hp]
  have hu := L36_aux3 hn
  have hL := (L36_aux2 hn).1
  have hL' := (L36_aux2 hn).2.1
  have h₁ : 1000 * L n ≤ (n : ℝ) ^ (1/10000 : ℝ) := by
    unfold powN at hu
    linarith only [hl,hu,hL']
  have h₂ : (j : ℝ)+1 ≤ 3 * (n : ℝ) ^ x := by
    have ht : (j : ℝ) ≤ 2 * nu n A :=
      (Nat.cast_le.mpr hj).trans (Nat.floor_le (by rw [h.2.1]; unfold powN; positivity))
    rw [h.2.1] at ht
    unfold powN at ht
    linarith only [ht,Real.one_le_rpow hp.le (show 0 ≤ x by linarith only [h.2.2.1])]
  have h₃ : (3 : ℝ) ≤ (n : ℝ) ^ (1/10000 : ℝ) := by linarith only [h₁,hL]
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hp'.le _))
  have h₅ := pow_le_pow_left₀ (show 0 ≤ 1000 * L n by linarith only [hL]) h₁ 2
  have h₆ := mul_le_mul h₅ h₄ (by positivity) (by positivity)
  rw [show (1000 * L n)^2 = 1000000 * (L n)^2 by ring, sq ((n : ℝ) ^ (1/10000 : ℝ)),
    ← Real.rpow_add hp',← Real.rpow_add hp',← Real.rpow_add hp'] at h₆
  refine h₆.trans ?_
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp.le
    (show 1/10000 + 1/10000 + (1/10000+x) ≤ 1 by linarith only [h.2.2.2])
set_option maxHeartbeats 800000 in
theorem L38_aux6 (hn : cutoff ≤ n) (h : Sparse n A x) (hk : Base n k)
    {j : ℕ} (hj : j ≤ samples n A) :
    Params n (n-A*j) (k-j) (A-1) := by
  have hL := (L36_aux2 hn).1
  have hL' : 0 < L n := by linarith only [hL]
  have hg := (L36_aux2 hn).2.2.2
  have ha := L38_aux4 hn h
  have hp := (L36_aux4 hn h).1
  have hu := L38_aux5 hn h hj
  have hj' := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  have hls : 100 ≤ Real.sqrt (L n) :=
    Real.le_sqrt_of_sq_le (by linarith only [hL])
  have hs : 1 / Real.sqrt (L n) ≤ 1/100 :=
    (div_le_iff₀ (by linarith only [hls])).mpr (by linarith only [hls])
  let z := (n : ℝ) / ((k : ℝ)+1)
  have hz : |z - g n| ≤ 1/100 := by
    have hw := hk.2.2
    rw [Nat.cast_succ] at hw
    exact hw.trans hs
  have he : z * ((k : ℝ)+1) = n := div_mul_cancel₀ _ (by positivity)
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  have ha' : (A : ℝ) ≤ 3 * L n := by linarith only [ha.2,hg.2,hL]
  have hz' : z ≤ 3 * L n := by linarith only [hz₂,hg.2,hL]
  have hk' : 10000 * L n * ((j : ℝ)+1) ≤ (k : ℝ)+1 := by
    apply le_of_mul_le_mul_left _ hL'
    have hb := mul_le_mul_of_nonneg_right hz' (show 0 ≤ (k : ℝ)+1 by positivity)
    have hf : 0 ≤ (L n)^2 * ((j : ℝ)+1) := by positivity
    linarith only [hb,hu,he,hf]
  have hlj := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (j : ℝ)+1)
  have hk'' : j < k := Nat.cast_lt.mp (show (j : ℝ) < k by
    linarith only [hL,hk',hlj,hj'])
  have hn' : (A : ℝ) * j * 100 ≤ n := by
    have ht := mul_le_mul_of_nonneg_right ha' hj'
    have hsq : L n ≤ (L n)^2 := by nlinarith only [hL]
    have hs' := mul_le_mul_of_nonneg_right hsq hj'
    linarith only [ht,hs',hu,sq_nonneg (L n),mul_nonneg hL'.le hj']
  have hn'' : A*j*100 ≤ n := by exact_mod_cast hn'
  have hp' : 0 < (k : ℝ)-j := sub_pos.mpr (Nat.cast_lt.mpr hk'')
  have hr : |((n-A*j : ℕ) : ℝ)/((k-j : ℕ) : ℝ) - z| ≤ 1/10 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hk''.le, Nat.cast_mul, abs_le]
    have hu₁ := mul_le_mul_of_nonneg_right hz' hj'
    have hu₂ := mul_le_mul_of_nonneg_right ha' hj'
    have hz₀ : 0 ≤ z := by unfold z; positivity
    have hb₁ := mul_nonneg hz₀ hj'
    have hb₂ := mul_nonneg (Nat.cast_nonneg A : (0 : ℝ) ≤ A) hj'
    rw [le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp',div_le_iff₀ hp']
    constructor <;> linarith only [hu₁,hu₂,hb₁,hb₂,hk',he,hL,hlj,hj',hz',hz₀]
  refine ⟨by omega, Nat.sub_le _ _, by omega, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith only [hz₁,hz₂,(abs_le.mp hr).1,(abs_le.mp hr).2]
  rw [Nat.cast_sub hp,Nat.cast_one]
  constructor <;> linarith only [hz₁,hz₂,(abs_le.mp hr).1,(abs_le.mp hr).2,ha.1,ha.2]
theorem L39_aux1 {G : Graph n} {P : Fam n} (hp : proper G P)
    (h : ∀ v : Fin n, ∃ U ∈ P, v ∈ U) : chi G ≤ P.card := by
  let c := fun v => (⟨Classical.choose (h v),(Classical.choose_spec (h v)).1⟩ : ↥P)
  have hc (v) : v ∈ (c v).val := (Classical.choose_spec (h v)).2
  have he : G.Colorable P.card := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => P.equivFin (c v)) ?_⟩
    intro v w hv he
    have h' : c v = c w := P.equivFin.injective he
    have hm := hc v
    rw [h'] at hm
    exact hp _ (c w).property v hm w (hc w) hv
  exact ENat.toNat_le_of_le_natCast he.chromaticNumber_le
theorem L39_aux2 (hn : cutoff ≤ n) (h : Sparse n A x) (u : ThinSetup n A k H j r) :
    Params n (n-A*j) (k-j) (A-1) := by
  have hj : j ≤ H.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp u.hj).1)
  exact L38_aux6 hn h u.hk (hj.trans (Nat.le_floor u.ht.1.1))
theorem L39_aux3 {i : Item n} (hi : i ∈ (sparseTrial A k H j r).C) :
    i.1 ∈ matchings H j ∧ i.2 ∈ shapes (leftV i.1) (k-j) (A-1) r ∧ admissS H i.2 :=
  (Finset.mem_filter.mp hi).2
theorem L39 (hn : cutoff ≤ n) (h : Sparse n A x) (u : ThinSetup n A k H j r) :
    (sparseTrial A k H j r).Valid (fibers A H) k := by
  intro G hG hbad
  have he : family A G = H := by simpa only [fibers,fiber,Finset.mem_filter,Finset.mem_univ,true_and] using hG
  have hk := (L39_aux2 hn h u).2.2.1
  unfold Trial.Z
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨hP,hQ,_⟩ := L39_aux3 hi
  obtain ⟨hs,hj,_⟩ := Finset.mem_filter.mp hP
  simp only [shapes,bins,Finset.mem_filter,Finset.mem_univ,true_and] at hQ
  obtain ⟨_,hq,hk',_⟩ := hQ.1
  have hnq : ¬ proper G i.2 := by
    intro hq'
    have hp : proper G (i.1 ∪ i.2) := by
      intro U hU
      rcases Finset.mem_union.mp hU with hu|hu
      · have hm := Finset.mem_powerset.mp hs hu
        rw [← he] at hm
        exact (Finset.mem_filter.mp hm).2.2
      exact hq' U hu
    have ht := L39_aux1 hp (by
      intro v
      by_cases hv : v ∈ unionV i.1
      · obtain ⟨U,hU,hv⟩ := Finset.mem_biUnion.mp hv
        exact ⟨U,Finset.mem_union.mpr (Or.inl hU),hv⟩
      have hv' : v ∈ unionV i.2 := by
        rw [hq]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩
      obtain ⟨U,hU,hv'⟩ := Finset.mem_biUnion.mp hv'
      exact ⟨U,Finset.mem_union.mpr (Or.inr hU),hv'⟩)
    have hu := Finset.card_union_le i.1 i.2
    omega
  simp only [sparseTrial, hnq, false_and, if_false]
theorem L40_aux1 {R : Block n} {c K : ℕ} {P : Fam n} (hp : P ∈ shapes R K c r) :
    disj P ∧ unionV P = R ∧ P.card = K ∧ (∀ U ∈ P, 1 ≤ U.card ∧ U.card ≤ c) ∧
    ∀ i ∈ Finset.Icc 1 c, (P.filter fun U => U.card = i).card = r i := by
  simp only [shapes,Finset.mem_filter] at hp
  obtain ⟨hb,he⟩ := hp
  obtain ⟨hd,hu,hk,ht⟩ := (Finset.mem_filter.mp hb).2
  exact ⟨hd,hu,hk,ht,he⟩
theorem L40_aux2 {R : Block n} {c K : ℕ} {P : Fam n} (hp : P ∈ shapes R K c r)
    {U : Block n} (hU : U ∈ P) : U ⊆ R := by
  rw [← (L40_aux1 hp).2.1]
  exact fun a ha => Finset.mem_biUnion.mpr ⟨U,hU,ha⟩
theorem L40_aux14 {H : Fam n} (hr : regular n A H) {P : Fam n} (hp : P ⊆ H) :
    (unionV P).card ≤ P.card * A := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ = ∑ _U ∈ P, A :=
      Finset.sum_congr rfl fun U hU => (hr.2.1 _ (hp hU)).1
    _ ≤ P.card * A := by simp
theorem L40_aux15 {H : Fam n} (hr : regular n A H) {D : Fam n}
    (hd : D ∈ matchings H j) : (leftV D).card = n-A*j := by
  obtain ⟨hs,hk,hp⟩ := Finset.mem_filter.mp hd
  have he : (unionV D).card = A*j := by
    rw [unionV, Finset.card_biUnion (show (D : Set (Block n)).PairwiseDisjoint id from hp)]
    calc
      _ = ∑ _U ∈ D, A :=
        Finset.sum_congr rfl fun U hU => (hr.2.1 _ (Finset.mem_powerset.mp hs hU)).1
      _ = _ := by simp [hk, mul_comm]
  rw [leftV,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_fin,he]
theorem L40_aux20 (hn : cutoff ≤ n) : (L n)^40 ≤ powN n (1/1000) := by
  obtain ⟨hp,hl⟩ := L36_aux1 hn
  have hL := (L36_aux2 hn).1
  have hL' := (L36_aux2 hn).2.1
  have h0 : (0 : ℝ) < n := by linarith only [hp]
  have hh : L n ≤ (n : ℝ)^(1/40000 : ℝ) := by
    rw [Real.rpow_def_of_pos h0, show Real.log n * (1/40000) =
      Real.log n / 80000 + Real.log n / 80000 by ring, Real.exp_add]
    have he := Real.add_one_le_exp (Real.log n / 80000)
    nlinarith only [hL',hl,he,sq_nonneg (Real.exp (Real.log n / 80000)-10^11)]
  refine (pow_le_pow_left₀ (by linarith only [hL]) hh 40).trans ?_
  rw [← Real.rpow_mul_natCast h0.le]
  norm_num [powN]
theorem L40_aux21 (hn : cutoff ≤ n) (h : Sparse n A x) :
    1 ≤ nu n A ∧ (L n)^40 * nu n A ≤ n ∧
    (L n)^40 ≤ nu n A ∧ (L n)^40 ≤ n ∧
    (L n)^40 * powN n (-1/750) ≤ 1 ∧
    1 ≤ eps n * (L n)^2 ∧ 0 < eps n ∧ eps n ≤ 1/10000 := by
  obtain ⟨hp,hl⟩ := L36_aux1 hn
  have hn0 : (0 : ℝ) < n := by linarith only [hp]
  have hL := (L36_aux2 hn).1
  have hL' : Real.log n ≤ L n := by
    have he := (L38_aux2 hn h).2.2.1
    nlinarith only [he,Real.log_two_lt_d9,hL]
  have hl' : 0 < Real.log n := by linarith only [hl]
  have he : eps n = 1/Real.log n/100 := by
    unfold eps err
    rw [min_eq_right ((div_le_iff₀ hl').mpr (by linarith only [hl]))]
  have hm := Real.one_le_rpow hp.le (show 0 ≤ x by linarith only [h.2.2.1])
  have hs := L40_aux20 hn
  unfold powN at hs
  rw [h.2.1,he]
  unfold powN
  have hx : (L n)^40 * (n : ℝ)^x ≤ n := by
    apply (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hn0.le x)).trans
    rw [← Real.rpow_add hn0]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp.le
      (show 1/1000+x ≤ 1 by linarith only [h.2.2.2])
  refine ⟨hm,hx,hs.trans (Real.rpow_le_rpow_of_exponent_le hp.le
    (by linarith only [h.2.2.1])),?_,?_,?_,by positivity,?_⟩
  · nlinarith only [hx,hm,show 0 ≤ (L n)^40 by positivity]
  · refine (mul_le_mul_of_nonneg_right hs
      (Real.rpow_nonneg hn0.le (-1/750))).trans ?_
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp.le (by norm_num)
  · field_simp
    nlinarith only [hL,hL']
  field_simp
  linarith only [hl]
theorem L40_aux22 (hn : cutoff ≤ n) (h : Sparse n A x) :
    (n : ℝ)^2 ≤ 2 * (L n)^2 * pwr (A-1) := by
  have hL := (L36_aux2 hn).1
  have hp : 0 < L n := by linarith only [hL]
  have hn' : (0 : ℝ) < n := by linarith only [(L36_aux1 hn).1]
  have ha := (L38_aux4 hn h).1
  have hb := (L36_aux4 hn h).1
  have h₂ := Real.log_two_gt_d9
  have he := (L38_aux2 hn h).2.2.1
  have hg : g n * Real.log 2 = 2 * Real.log n - 2 * Real.log (L n) - 2 * Real.log 2 := by
    unfold g
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by linarith only [h₂]),mul_assoc,← he]
  unfold pwr
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow,Real.log_pow,
    Nat.cast_sub hb,Nat.cast_one]
  push_cast
  linarith only [hg,mul_le_mul_of_nonneg_right ha
    (show 0 ≤ Real.log 2 by linarith only [h₂]),h₂]
theorem L40_aux23 {m M b : ℕ} (hm : m ≤ M) (hb : b ≤ M) :
    (nu M b - nu m b) * ((M : ℝ)-b) ≤
      ((M : ℝ)-m) * b * nu M b := by
  cases b with
  | zero =>
    simp [nu]
  | succ b =>
    have hs (l : ℕ) (hl : m ≤ l) : l.choose (b+1) ≤
        m.choose (b+1) + (l-m) * l.choose b := by
      induction l, hl using Nat.le_induction with
      | base => simp
      | succ l hl ih =>
        have h' := Nat.mul_le_mul_left (l-m)
          (Nat.choose_le_choose b (show l ≤ l+1 by omega))
        have h'' := Nat.choose_le_choose b (show l ≤ l+1 by omega)
        rw [Nat.choose_succ_succ,show l+1-m = l-m+1 by omega,add_mul,one_mul,show b.succ = b+1 from rfl]
        omega
    have he : (M.choose (b+1) : ℝ) - m.choose (b+1) ≤ ((M : ℝ)-m)*M.choose b := by
      have hu : (M.choose (b+1) : ℝ) ≤ m.choose (b+1) + ((M-m : ℕ) : ℝ) * M.choose b := by
        exact_mod_cast hs M hm
      rw [Nat.cast_sub hm] at hu
      linarith only [hu]
    have hu : (M.choose (b+1) : ℝ) * ((b+1 : ℕ) : ℝ) =
        (M.choose b : ℝ) * ((M : ℝ) - b) := by
      have h' := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq M b)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at h'
      exact h'
    have hM : (0 : ℝ) ≤ (M : ℝ) - ((b+1 : ℕ) : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hb)
    have hm' : (m : ℝ) ≤ M := Nat.cast_le.mpr hm
    have hi : (M.choose (b+1) - (m.choose (b+1) : ℝ)) * ((M : ℝ) - ((b+1 : ℕ) : ℝ)) ≤
        ((M : ℝ)-m) * ((b+1 : ℕ) : ℝ) * M.choose (b+1) := by
      have h' := mul_le_mul_of_nonneg_right he hM
      have heq := congrArg (fun z : ℝ => ((M : ℝ)-m)*z) hu
      have hpos := mul_nonneg (sub_nonneg.mpr hm') (Nat.cast_nonneg (M.choose b))
      push_cast at *
      linarith only [h',heq,hpos]
    unfold nu
    linarith only [mul_le_mul_of_nonneg_right hi
      (by positivity : (0 : ℝ) ≤ (2 : ℝ)^(-d (b+1)))]
theorem L40_aux24 (hn : cutoff ≤ n) (h : Sparse n A x) :
    (n : ℝ) * nu n A ≤ 2 * (L n)^2 * nu n (A-1) := by
  have ha := (L36_aux4 hn h).1
  have hb := (L36_aux4 hn h).2.1
  have hn0 : (0 : ℝ) < n := by linarith only [(L36_aux1 hn).1]
  have he : nu n A * (A : ℝ) * pwr (A-1) =
      nu n (A-1) * ((n : ℝ) - (A-1 : ℕ)) := by
    have ht := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n (A-1))
    rw [Nat.sub_add_cancel ha,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at ht
    have hd : -d A + ((A-1 : ℕ) : ℝ) = -d (A-1) := by
      unfold d
      rw [Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub ha,Nat.cast_one]
      ring
    unfold nu pwr
    rw [← Real.rpow_natCast,show ∀ a b c e : ℝ, a*b*c*e = a*c*(b*e) by intros; ring,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),hd,ht]
    ring
  have hm : 0 < nu n A := by rw [h.2.1]; exact Real.rpow_pos_of_pos hn0 _
  have hv : 0 ≤ nu n (A-1) := by unfold nu; positivity
  have ha' : (1 : ℝ) ≤ A := by exact_mod_cast ha
  have hi : nu n A * pwr (A-1) ≤ nu n (A-1) * n := by
    have ht := mul_le_mul_of_nonneg_left ha' (show 0 ≤ nu n A * pwr (A-1) by unfold pwr; positivity)
    linarith only [ht,he,mul_nonneg hv (Nat.cast_nonneg (A-1))]
  apply le_of_mul_le_mul_right _ hn0
  linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg (L n)),
    mul_le_mul_of_nonneg_left (L40_aux22 hn h) hm.le]
theorem L40_aux25 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) :
    85*n ≤ 100*(leftV H).card ∧
    (leftV H).card ≤ n-A*j ∧
    (n : ℝ) - (leftV H).card ≤ 2*A*nu n A ∧
    ((n-A*j : ℕ) : ℝ) - (leftV H).card ≤
      2*A*nu n A * powN n (-1/750) := by
  have hU : (unionV H).card ≤ H.card*A := L40_aux14 u.ht.1 (fun _ hv => hv)
  have hj : j ≤ H.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp u.hj).1)
  have hu : ((unionV H).card : ℝ) ≤ H.card*(A : ℝ) := by exact_mod_cast hU
  have hk : (unionV H).card ≤ n := by simpa using (unionV H).card_le_univ
  have he : (leftV H).card = n - (unionV H).card := by
    rw [leftV, Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_fin]
  have he' : ((leftV H).card : ℝ) = (n : ℝ) - (unionV H).card := by rw [he,Nat.cast_sub hk]
  have hs : ((unionV H).card : ℝ) ≤ 2 * A * nu n A := by
    linarith only [hu,mul_le_mul_of_nonneg_right u.ht.1.1 (Nat.cast_nonneg A)]
  have hl := (L36_aux2 hn).1
  have hr := (L38_aux2 hn h).2.1
  have ha : 200 * (A : ℝ) ≤ (L n)^40 := by
    have hq := pow_le_pow_right₀ (show 1 ≤ L n by linarith only [hl]) (by decide : 2 ≤ 40)
    nlinarith only [hl,hr,hq]
  have hm := (L40_aux21 hn h).1
  have h₁ : 100 * (unionV H).card ≤ n := by
    have hw := mul_le_mul_of_nonneg_right ha (show 0 ≤ nu n A by linarith only [hm])
    exact_mod_cast (show 100 * ((unionV H).card : ℝ) ≤ n by
      linarith only [hs,hw,(L40_aux21 hn h).2.1])
  obtain ⟨D,hD⟩ := (Finset.mem_filter.mp u.hj).2
  have h₂ : (leftV H).card ≤ n-A*j := by
    rw [← L40_aux15 u.ht.1 hD]
    apply Finset.card_le_card
    intro a ha
    obtain ⟨hv,hw⟩ := Finset.mem_sdiff.mp ha
    refine Finset.mem_sdiff.mpr ⟨hv,fun hh => ?_⟩
    obtain ⟨V,hV,hv⟩ := Finset.mem_biUnion.mp hh
    exact hw (Finset.mem_biUnion.mpr ⟨V,Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1 hV,hv⟩)
  have h₃ : A*j ≤ n := by
    have ha' := (L39_aux2 hn h u).1
    have hp : 0 < n := Nat.cast_pos.mp (by linarith only [(L36_aux1 hn).1] : (0 : ℝ) < n)
    omega
  refine ⟨by omega,h₂,by linarith only [he',hs],?_⟩
  have ht := u.unused
  rw [Nat.cast_sub hj] at ht
  rw [Nat.cast_sub h₃,Nat.cast_mul]
  linarith only [he',hu,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg A)]
set_option maxHeartbeats 1000000 in
theorem L40_aux26 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) {m : ℕ} (hm : (leftV H).card ≤ m) (hm' : m ≤ n) :
    0 < nu m (A-1) ∧ (n : ℝ) * nu n A ≤ (L n)^3 * nu m (A-1) ∧
    4 * ((A-1 : ℕ) : ℝ) ≤ m ∧
    (nu n (A-1) - nu m (A-1)) * n ≤
      4 * ((n : ℝ)-m) * A * nu m (A-1) := by
  let B := A-1
  have hl := (L36_aux2 hn).1
  have hl' : 0 < L n := by linarith only [hl]
  have hn' : (0 : ℝ) < n := by linarith only [(L36_aux1 hn).1]
  have ha' := (L38_aux2 hn h).2.1
  have ha : (A : ℝ) ≤ 3 * L n := by linarith only [hl,ha']
  have hb : (B : ℝ) ≤ A := Nat.cast_le.mpr (Nat.sub_le _ _)
  have ht := L40_aux21 hn h
  have hq := pow_le_pow_right₀ (show 1 ≤ L n by linarith only [hl]) (by decide : 3 ≤ 40)
  have hw : 1000 * (L n)^2 ≤ (L n)^40 := by
    linarith only [hq,mul_le_mul_of_nonneg_right (show 1000 ≤ L n by linarith only [hl])
      (sq_nonneg (L n))]
  have hqm : 1000 * (L n)^2 * nu n A ≤ n := (mul_le_mul_of_nonneg_right hw
    (show 0 ≤ nu n A by linarith only [ht.1])).trans ht.2.1
  have hm₁ : (m : ℝ) ≤ n := Nat.cast_le.mpr hm'
  have hm₂ : (85 : ℝ)*n ≤ 100*m := by
    exact_mod_cast ((L40_aux25 hn h u).1.trans (Nat.mul_le_mul_left 100 hm))
  have ha₁ : 4*(B : ℝ) ≤ m := by
    nlinarith only [hl,ha,hb,hm₂,hw,ht.2.2.2.1]
  have ha₂ : ((n : ℝ)-m)*B*4 ≤ n := by
    have hall : (n : ℝ)-m ≤ 2*A*nu n A := by
      linarith only [(L40_aux25 hn h u).2.2.1,
        (Nat.cast_le.mpr hm : ((leftV H).card : ℝ) ≤ m)]
    have hz := mul_le_mul hall (hb.trans ha) (Nat.cast_nonneg B)
      (show 0 ≤ 2*A*nu n A from mul_nonneg (by positivity) (by linarith only [ht.1]))
    have hh := mul_le_mul_of_nonneg_right ha (show 0 ≤ L n * nu n A from
      mul_nonneg hl'.le (by linarith only [ht.1]))
    linarith only [hz,hh,hqm,hn']
  have hv : 0 ≤ nu n B := by unfold nu; positivity
  have he := L40_aux23 hm' (show B ≤ n from (Nat.sub_le _ _).trans (L36_aux4 hn h).2.1)
  have hx : 0 ≤ nu n B - nu m B :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.choose_le_choose _ hm')) (by positivity))
  have hi : (nu n B - nu m B) * n ≤ 2 * (((n : ℝ)-m)*B) * nu n B := by
    linarith only [he,mul_le_mul_of_nonneg_left (show 2*(B : ℝ) ≤ n by
      linarith only [ha₁,hm₁,show 0 ≤ (B : ℝ) by positivity]) hx]
  have hv' : nu n B ≤ 2 * nu m B := by
    apply le_of_mul_le_mul_right _ hn'
    linarith only [hi,mul_le_mul_of_nonneg_right ha₂ hv]
  have hj : (n : ℝ) * nu n A ≤ 4 * (L n)^2 * nu m B := by
    have hb' : (n : ℝ) * nu n A ≤ 2 * (L n)^2 * nu n B := L40_aux24 hn h
    linarith only [hb',mul_le_mul_of_nonneg_left hv' (sq_nonneg (L n))]
  have hv₀ : 0 < nu m B := by
    by_contra! hz
    have ht' := mul_le_mul_of_nonneg_right (sq_nonneg (L n))
      (show 0 ≤ -nu m B by linarith only [hz])
    linarith only [hj,ht',mul_le_mul_of_nonneg_left ht.1 hn'.le,hn']
  refine ⟨hv₀,hj.trans ?_,ha₁,?_⟩
  · apply mul_le_mul_of_nonneg_right _ hv₀.le
    linarith only [mul_le_mul_of_nonneg_right (show 4 ≤ L n by linarith only [hl])
      (sq_nonneg (L n))]
  have hb' := mul_le_mul (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hm₁))
    hv' hv (mul_nonneg (sub_nonneg.mpr hm₁) (Nat.cast_nonneg A))
  change (nu n B - nu m B) * n ≤ 4 * ((n : ℝ)-m) * A * nu m B
  linarith only [hi,hb']
theorem L40_aux27 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) :
    let B := A-1
    let f := edgesIn B r
    let b := (r B : ℝ)
    let T := topCount (n-A*j) (k-j) B
    1 ≤ B ∧ b ≤ n ∧ 0 ≤ f ∧ f ≤ (n : ℝ) * A ∧
      |b - T| ≤ (L n)^4 ∧ (n : ℝ)^2 ≤ 4 * d n ∧ 0 < d n := by
  let B := A-1
  have hL := (L36_aux2 hn).1
  have ha := (L38_aux2 hn h).1
  have hb : 1 ≤ B := by
    have ht : (2 : ℝ) ≤ A := by linarith only [hL,ha]
    have : 2 ≤ A := by exact_mod_cast ht
    omega
  have hi : B ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hb,le_rfl⟩
  have hr := u.profile.1
  have hk : (r B : ℝ) ≤ n := by
    have hu := Finset.single_le_sum (fun i _ => Nat.zero_le (r i)) hi
    rw [hr.1] at hu
    exact Nat.cast_le.mpr (hu.trans ((Nat.sub_le k j).trans (by have := u.hk.2.1; omega)))
  have hn' : 2 ≤ (n : ℝ) := by
    linarith only [(L36_aux1 hn).2,Real.log_natCast_nonneg n,Real.log_le_self
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hd : (n : ℝ)^2 ≤ 4*d n := by
    rw [d,Nat.cast_choose_two]
    nlinarith only [hn']
  refine ⟨hb,hk,?_,?_,?_,hd,by nlinarith only [hn',hd]⟩
  · exact Finset.sum_nonneg fun i _ => by unfold d; positivity
  · have hw : (∑ i ∈ Finset.Icc 1 B, (i : ℝ) * r i) = ((n-A*j : ℕ) : ℝ) :=
      by exact_mod_cast hr.2.1
    calc
      _ ≤ ∑ i ∈ Finset.Icc 1 B, (i : ℝ) * r i * A := by
        apply Finset.sum_le_sum
        intro i hii
        have hi' : (i : ℝ) ≤ A := Nat.cast_le.mpr
          ((Finset.mem_Icc.mp hii).2.trans (Nat.sub_le _ _))
        have ht : (i : ℝ) - 1 ≤ 2 * A := by linarith only [hi', show 0 ≤ (A : ℝ) by positivity]
        rw [d,Nat.cast_choose_two]
        linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (i : ℝ)*r i)]
      _ ≤ _ := by
        rw [← Finset.sum_mul,hw]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  · exact (Finset.single_le_sum (s := Finset.Icc 1 B)
      (f := fun i => |(r i : ℝ) - (k-j : ℕ)*distSize B
        (zeta (n-A*j) (k-j) B) i|) (fun _ _ => abs_nonneg _) hi).trans hr.2.2.2.2
set_option maxHeartbeats 900000 in
theorem L40_aux29 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) :
    let B := A-1
    let b := (r B : ℝ)
    let f := edgesIn B r
    f^2/d n ≤ 40*(L n)^2 ∧ b*n/pwr B ≤ 2*(L n)^2 := by
  obtain ⟨_,hb,hf,hu,_,hd,hp⟩ := L40_aux27 hn h u
  have ha := (L38_aux2 hn h).2.1
  constructor
  · apply (div_le_iff₀ hp).mpr
    have h₁ := pow_le_pow_left₀ hf (hu.trans (mul_le_mul_of_nonneg_left ha
      (Nat.cast_nonneg n))) 2
    have h₂ := mul_le_mul_of_nonneg_right hd (sq_nonneg (L n))
    linarith only [h₁,h₂,mul_nonneg (sq_nonneg (L n)) hp.le]
  apply (div_le_iff₀ (show 0 < pwr (A-1) by unfold pwr; positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n),L40_aux22 hn h]
section
open Finset Real
variable{R U:Block n}{K c t:ℕ}
lemma L40_s1(ht:t∈Icc 1 c)(hu:U∈R.powersetCard t)(hr:0<r t):
  #{P∈shapes R (K+1) c r | U∈P}=
  #(shapes (R\U) K c (fun i=>if i=t then r i-1 else r i)):=by
 obtain ⟨hs,rfl⟩:=mem_powersetCard.1 hu
 let q:=fun i=>if i=#U then r i-1 else r i
 have hn(P)(hp:P∈shapes (R\U) K c q):U∉P:=by
  obtain ⟨a,ha⟩:=card_pos.mp (mem_Icc.1 ht).1
  intro h
  simp only[shapes,bins,mem_filter] at hp
  exact (mem_sdiff.1 (hp.1.2.2.1 ▸ (show a∈unionV P from mem_biUnion.2 ⟨U,h,ha⟩):
   a∈R\U)).2 ha
 have e(P:Fam n)(h:U∉P):
   insert U P∈shapes R (K+1) c r↔P∈shapes (R\U) K c q:=by
  have ef(i:ℕ):
    #{V∈insert U P | #V=i}=r i↔#{V∈P | #V=i}=q i:=by
   rw[filter_insert]
   split<;>simp only[q,card_insert_of_notMem (show U∉{V∈P | #V=i} by simp[h])]
   all_goals grind
  have ed:disj (insert U P)↔disj P∧Disjoint U (unionV P):=by
   simp[disj,Set.pairwise_insert,unionV,disjoint_biUnion_right]
   grind[Disjoint.symm]
  have eu:Disjoint U (unionV P)∧U∪unionV P=R↔unionV P=R\U:=by
   simp[Finset.ext_iff,disjoint_left,Finset.subset_iff] at hs ⊢
   grind
  simp only[shapes,bins,mem_filter,mem_univ,true_and,ed,card_insert_of_notMem h,
   Nat.succ.injEq,forall_mem_insert,ef]
  rw[show unionV (insert U P)=U∪unionV P from biUnion_insert,<-eu]
  have:=mem_Icc.1 ht;tauto
 refine card_bij' (fun P _=>P.erase U) (fun P _=>insert U P) ?_ ?_ ?_ ?_
 ·intro P hp
  rw[<-e _ (notMem_erase _ _),insert_erase (mem_filter.1 hp).2]
  exact (mem_filter.1 hp).1
 ·exact fun P hp=>mem_filter.2 ⟨(e P (hn P hp)).mpr hp,mem_insert_self ..⟩
 ·exact fun P hp=>insert_erase (mem_filter.1 hp).2
 exact fun P hp=>erase_insert (hn P hp)
lemma L40_s2(hk:∑i∈Icc 1 c,r i=K)(hm:∑i∈Icc 1 c,i*r i=#R):
  let C:=shapes R K c r
  (#C:ℝ)=multiplicity #R c r∧
  ∀t∈Icc 1 c,∀f:Block n->ℝ,(∑U∈R.powersetCard t,f U)<=0->
   (∑P∈C,∑U∈P with #U=t,f U)<=0:=by
 induction K generalizing R r with
 | zero=>
  have a:=(sum_eq_zero_iff_of_nonneg fun i _=>Nat.zero_le (r i)).mp hk
  have he:R=∅:=card_eq_zero.1 (hm.symm.trans (sum_eq_zero fun i hi=>by simp[a i hi]))
  subst R
  have hs:shapes (∅:Block n) 0 c r={∅}:=by
   ext P
   simp[shapes,bins]
   constructor
   ·tauto
   rintro rfl
   simp[disj,unionV]
   exact fun i h j=>(a i (mem_Icc.2 ⟨h,j⟩)).symm
  have hw:(∏i∈Icc 1 c,(i.factorial:ℝ)^r i*(r i).factorial)=1:=
   prod_eq_one fun i hi=>by simp[a i hi]
  simp[hs,multiplicity,hw]
 | succ K ih=>
  let C:=shapes R (K+1) c r
  have e(t)(ht:t∈Icc 1 c)(hr:0<r t):
    (#C:ℝ)=multiplicity #R c r∧
    ∀f:Block n->ℝ,(∑U∈R.powersetCard t,f U)<=0->
     (∑P∈C,∑U∈P with #U=t,f U)<=0:=by
   let q:=fun i=>if i=t then r i-1 else r i
   have hq(i):r i=q i+if i=t then 1 else 0:=by
    by_cases h:i=t<;>simp[q,h];omega
   have a:∑i∈Icc 1 c,q i=K:=by
    conv at hk=>lhs;arg 2;ext i;rw[hq i]
    simpa[sum_add_distrib,ht] using hk
   have b:(∑i∈Icc 1 c,i*q i)+t=#R:=by
    conv at hm=>lhs;arg 2;ext i;rw[hq i]
    simpa[mul_add,mul_ite,sum_add_distrib,ht] using hm
   let z:=multiplicity (#R-t) c q
   have hz:0<z:=by unfold z multiplicity;positivity
   have hf(f:Block n->ℝ):
     (∑P∈C,∑U∈P with #U=t,f U)=z*∑U∈R.powersetCard t,f U:=by
    calc
     _=∑P∈C,∑U∈R.powersetCard t,if U∈P then f U else 0:=by
      refine sum_congr rfl fun P hp=>?_
      rw[<-sum_filter]
      simp only[C,shapes,bins,mem_filter] at hp
      have hu:=hp.1.2.2.1
      congr 1
      ext U
      have h(hU:U∈P):U⊆R:=hu ▸ fun _ h=>mem_biUnion.2 ⟨U,hU,h⟩
      simp only[mem_filter,mem_powersetCard]
      tauto
     _=_:=by
      rw[sum_comm,mul_sum]
      refine sum_congr rfl fun U hu=>?_
      rw[<-sum_filter,sum_const,nsmul_eq_mul,L40_s1 ht hu hr]
      have he:(R\U).card=#R-t:=by
       rw[card_sdiff_of_subset (mem_powersetCard.1 hu).1,(mem_powersetCard.1 hu).2]
      rw[(ih a (show (∑i∈Icc 1 c,i*q i)=(R\U).card by omega)).1,he]
   refine ⟨?_,fun f h=>(hf f).trans_le (mul_nonpos_of_nonneg_of_nonpos hz.le h)⟩
   have g:=hf fun _=>1
   have hc:=sum_congr (s₁:=C) (g:=fun _=>(r t:ℝ)) rfl
    fun P hp=>show (∑U∈P with #U=t,(1:ℝ))=r t by
     simp only[C,shapes,mem_filter] at hp
     simp[hp.2 t ht]
   rw[hc] at g; simp at g
   let W:=fun (p:Profile)(i:ℕ)=>(i.factorial:ℝ)^p i*(p i).factorial
   have w:(∏i∈Icc 1 c,W r i)=(r t:ℝ)*t.factorial*∏i∈Icc 1 c,W q i:=by
    have u:(∏i∈(Icc 1 c).erase t,W r i)=∏i∈(Icc 1 c).erase t,W q i:=
     prod_congr rfl fun i hi=>by simp[W,q,(mem_erase.1 hi).1]
    rw[<-prod_erase_mul _ (W r) ht,<-prod_erase_mul _ (W q) ht,u]
    unfold W
    rw[show r t=q t+1 by simpa using hq t,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring
   unfold multiplicity;apply (eq_div_iff (by positivity)).2
   rw[w,<-mul_assoc,<-mul_assoc,g,<-Nat.choose_mul_factorial_mul_factorial (show t<=#R by omega)]
   have h:=div_mul_cancel₀ ((#R-t).factorial:ℝ) (show (∏i∈Icc 1 c,W q i)≠0 by unfold W;positivity)
   push_cast
   unfold z multiplicity
   unfold W at h ⊢
   linear_combination (R.card.choose t:ℝ)*t.factorial*h
  obtain ⟨i,hi,hr⟩:∃i∈Icc 1 c,0<r i:=by
   by_contra! h
   have:=sum_eq_zero (s:=Icc 1 c) (f:=r) fun i hi=>Nat.eq_zero_of_le_zero (h i hi)
   omega
  refine ⟨(e i hi hr).1,fun t ht f h=>?_⟩
  by_cases a:0<r t
  ·exact (e t ht a).2 f h
  apply sum_nonpos
  intro P hp
  simp only[shapes,mem_filter] at hp
  rw[card_eq_zero.1 ((hp.2 t ht).trans (Nat.eq_zero_of_not_pos a)),sum_empty]
lemma L40_s3(D:Block n){l:ℕ}(hc:l<=#R)
  {z:ℝ} (hz:0<=z)(hb:(#D:ℝ)*t<=z*((#R+1-l:ℕ):ℝ)):
  (∑U∈R.powersetCard t,if l<=(U∩D).card then (1:ℝ) else 0)<=
   (#(R.powersetCard t):ℝ)*z^l:=by
 by_cases ht:l<=t
 case neg=>
  refine le_trans (sum_nonpos ?_) (by positivity)
  intro U hu
  have h:(U∩D).card<=t:=(card_le_card inter_subset_left).trans_eq (mem_powersetCard.1 hu).2
  rw[if_neg (by omega)]
 let B:={U∈R.powersetCard t | l<=(U∩D).card}
 let E:=(R∩D).powersetCard l
 have a:B⊆E.biUnion fun W=>((R\W).powersetCard (t-l)).image (·∪W):=by
  intro U hu
  simp only[B,E,mem_biUnion,mem_filter,mem_image,mem_powersetCard] at hu ⊢
  obtain ⟨⟨hs,he⟩,h⟩:=hu
  obtain ⟨W,hw⟩:=powersetCard_nonempty.mpr h
  obtain ⟨hw,hc⟩:=mem_powersetCard.1 hw
  have i:=hw.trans inter_subset_left
  exact ⟨W,⟨hw.trans (inter_subset_inter hs (Subset.refl _)),hc⟩,U\W,
   ⟨sdiff_subset_sdiff hs (Subset.refl _),by rw[card_sdiff_of_subset i,he,hc]⟩,sdiff_union_of_subset i⟩
 have b:#B<=#D^l*(#R-l).choose (t-l):=by
  refine ((card_le_card a).trans card_biUnion_le).trans ?_
  calc
   _<=∑_∈E,(#R-l).choose (t-l):=by
    refine sum_le_sum fun W hw=>card_image_le.trans ?_
    obtain ⟨hs,he⟩:=mem_powersetCard.1 hw
    rw[card_powersetCard,card_sdiff_of_subset (hs.trans inter_subset_left),he]
   _<=_:=by
    simp[E]
    refine Nat.mul_le_mul_right _ ((Nat.choose_le_pow _ _).trans ?_)
    exact Nat.pow_le_pow_left (card_le_card inter_subset_right) _
 have g:#B*(#R+1-l)^l<=R.card.choose t*(#D*t)^l:=by
  have x:=Nat.pow_sub_le_descFactorial #R l
  have y:=Nat.descFactorial_le_pow t l
  rw[Nat.descFactorial_eq_factorial_mul_choose] at x y
  refine (Nat.mul_le_mul b x).trans ?_
  rw[mul_pow]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ y))
  have w:R.card.choose t*t.choose l=R.card.choose l*(#R-l).choose (t-l):=Nat.choose_mul ht
  rw[show R.card.choose t*(#D^l*(l.factorial*t.choose l))=
   R.card.choose t*t.choose l*(#D^l*l.factorial) by ring,w]
  apply le_of_eq;ring
 have hp:0<((#R+1-l:ℕ):ℝ):=Nat.cast_pos.2 (by omega)
 rw[sum_boole,card_powersetCard]
 apply le_of_mul_le_mul_right _ (pow_pos hp l)
 rw[mul_assoc,<-mul_pow]
 exact le_trans (by exact_mod_cast g) (mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ (by positivity) hb _) (by positivity))
variable(hn:cutoff<=n)(h:Sparse n A x)(u:ThinSetup n A k H j r)
include hn h
lemma L40_s4:
  let z:=powN n (1/10000)
  10^25<=(n:ℝ)∧1<=L n∧10^6*L n<=z∧
  2<=A∧(A:ℝ)<=z∧(n:ℝ)^2<=z^2*pwr (A-1)∧1<=eps n*z:=by
 have big(m:ℕ)(a:10^26<=m)(b:2^m<=n):10^25<=log n:=by
  have e:=log_le_log (by positivity) (show (2:ℝ)^m<=n by exact_mod_cast b)
  rw[log_pow] at e
  nlinarith only[e,show (10:ℝ)^26<=m by exact_mod_cast a,log_two_gt_d9]
 have aux(x:ℕ)(hx:100<=x)(h:(fun m:ℕ=>2^m)^[5] x<=n):
   10^25<=log n:=by
  have i(k:ℕ):k<=2^k:=Nat.lt_two_pow_self.le
  exact big _ ((show 10^26<=(2:ℕ)^100 by norm_num).trans
   (Nat.pow_le_pow_right (by decide) (hx.trans ((i _).trans ((i _).trans (i _)))))) h
 unfold cutoff at hn
 have hl:=aux 10000 (by decide) hn
 clear hn
 have hn':(0:ℝ)<n:=by linarith[log_le_self (Nat.cast_nonneg (α:=ℝ) n)]
 have l:L n*log 2=log n:=div_mul_cancel₀ _ (log_pos (by norm_num)).ne'
 have p:0<L n:=div_pos (by linarith) (log_pos (by norm_num))
 have d:log n<=L n:=by nlinarith only[l,p,log_two_lt_d9]
 have w:10^6*L n<=powN n (1/10000):=by
  rw[powN,rpow_def_of_pos hn',show log n*(1/10000)=log n/20000+log n/20000 by ring,exp_add]
  nlinarith only[l,p,hl,log_two_gt_d9,add_one_le_exp (log n/20000),
   sq_nonneg (exp (log n/20000)-10^11)]
 have g':g n*log 2=2*log n-2*log (L n)-2*log 2:=by
  unfold g
  rw[sub_mul,sub_mul,div_mul_cancel₀ _ (log_pos (by norm_num)).ne',mul_assoc,l]
 obtain ⟨u,v⟩:=abs_le.1 h.1
 have o:=log_pos (by norm_num:(1:ℝ)<2)
 have ha:2<=A:=by
  have e:=log_le_sub_one_of_pos (show 0<L n/8 by positivity)
  rw[log_div p.ne' (by norm_num)] at e
  exact_mod_cast (show (2:ℝ)<=A by nlinarith only[e,g',u,l,p,hl,d,log_two_gt_d9,log_two_lt_d9,log_le_self (by norm_num:(0:ℝ)<=8)])
 have e:10^25<=(n:ℝ):=hl.trans (log_le_self hn'.le)
 have t:1<=L n:=by linarith
 refine ⟨e,t,w,ha,?_,?_,?_⟩
 ·unfold g at v
  linarith[div_nonneg (mul_nonneg (by norm_num:(0:ℝ)<=2) (log_nonneg t)) o.le]
 ·apply le_trans (b:=(256*L n)^2*pwr (A-1))
  ·unfold pwr
   apply (log_le_log_iff (by positivity) (by positivity)).mp
   rw[log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    log_mul (by norm_num) p.ne',Nat.cast_sub (by omega:1<=A),
    show (256:ℝ)=2^8 by norm_num,log_pow]
   push_cast
   linarith[mul_le_mul_of_nonneg_right u o.le]
  unfold pwr
  gcongr;linarith
 have h':0<log n:=by linarith
 rw[eps,err,min_eq_right ((div_le_iff₀ h').mpr (by linarith))]
 field_simp
 linarith
include u
lemma L40_s5:
  let z:=powN n (1/10000)
  1<=nu n A∧z^10*nu n A<=n∧(n:ℝ)-(n-A*j:ℕ)<=2*z*nu n A∧
   85*n<=100*(n-A*j)∧2200*z^2<=z^10:=by
 obtain ⟨a,l,w,_,d,_⟩:=L40_s4 hn h
 let z:=powN n (1/10000)
 have p:10^6<=z:=by linarith
 have o:1<=(n:ℝ):=by linarith
 have i:0<(n:ℝ):=by linarith
 have b:1<=nu n A:=h.2.1.symm ▸ one_le_rpow o (by linarith[h.2.2.1]:0<=x)
 have c:z^10*nu n A<=n:=by
  rw[h.2.1]
  unfold z powN
  rw[<-rpow_mul_natCast i.le,<-rpow_add i]
  simpa using rpow_le_rpow_of_exponent_le o (show 1/10000*((10:ℕ):ℝ)+x<=1 by
   push_cast;linarith[h.2.2.2])
 have v:2200*z^2<=z^10:=by
  nlinarith only[pow_le_pow_right₀ (show 1<=z by linarith) (by decide:3<=10),
   mul_le_mul_of_nonneg_right p (sq_nonneg z),sq_nonneg z]
 have hj:=Nat.lt_succ_iff.mp (mem_range.1 (mem_filter.1 u.hj).1)
 have e:((A*j:ℕ):ℝ)<=2*z*nu n A:=by
  rw[Nat.cast_mul,mul_comm 2,mul_assoc]
  exact mul_le_mul d ((Nat.cast_le.2 hj).trans u.ht.1.1) (by positivity) (by linarith)
 have f:100*(A*j)<=n:=by
  exact_mod_cast (show 100*((A*j:ℕ):ℝ)<=n by linarith only[c,e,mul_le_mul_of_nonneg_right (show 200*z<=z^10 by nlinarith only[v,p]) (show 0<=nu n A by linarith)])
 refine ⟨b,c,?_,by omega,v⟩
 rw[Nat.cast_sub (by omega:A*j<=n)]
 linarith
omit hn h u in
lemma L40_s6(hr:regular n A H){P:Fam n}(hs:P⊆H):
  (#(unionV P):ℝ)<=#P*(A:ℝ):=by
 norm_cast
 refine card_biUnion_le.trans ?_
 simpa using sum_le_sum (s:=P) (f:=fun U=>#U) (g:=fun _=>A) fun U hu=>(hr.2.1 _ (hs hu)).1.le
set_option maxHeartbeats 1400000 in
lemma L40_s7
  (hm:#R=n-A*j):
  let C:=shapes R (k-j) (A-1) r
  let m:=multiplicity (n-A*j) (A-1) r
  (1-eps n)*m<=(#(C.filter (admissS H)):ℝ)∧(#(C.filter (admissS H)):ℝ)<=m:=by
 let C:=shapes R (k-j) (A-1) r
 obtain ⟨a,l,w,_,d,_,e⟩:=L40_s4 hn h
 obtain ⟨_,_,_,b,c⟩:=L40_s5 hn h u
 rw[<-hm] at b
 have o:1<=(n:ℝ):=by linarith
 have i:0<(n:ℝ):=by linarith
 have an:10^25<=n:=by exact_mod_cast a
 let p:=fun y=>powN n (y-999/1000)
 let δ:=p x^1101+#H*p 0^2
 let F:=fun U:Block n=>(if 1101<=(U∩unionV H).card then (1:ℝ) else 0)+
   ∑V∈H,if 2<=(U∩unionV (component H V)).card then (1:ℝ) else 0
 have hh:=u.ht.1.1.trans_eq (congrArg (2*·) h.2.1)
 have he:(n:ℝ)*δ<=eps n:=by
  let Z:=powN n (1/10000)
  have v:3<=Z:=by linarith
  have w:Z⁻¹<=1/3:=by rw[<-one_div];gcongr
  have l(t:ℕ)(a b:ℝ)(h:(a-999/1000)*t+b+1+2/10000<=0):
    (n:ℝ)*(powN n b*p a^t)*Z<=1/3:=by
   apply le_trans _ w
   unfold p Z powN
   rw[<-rpow_mul_natCast i.le,<-rpow_add i,mul_comm (n:ℝ),<-rpow_add_one i.ne',<-rpow_add i,<-rpow_neg i.le]
   apply rpow_le_rpow_of_exponent_le o
   linarith
  have g:=l 1101 x 0 (by push_cast;linarith[h.2.2.2])
  rw[powN,rpow_zero,one_mul] at g
  have j:=l 2 0 x (by push_cast;linarith[h.2.2.2])
  have iz:0<Z:=by linarith
  apply le_of_mul_le_mul_right _ iz
  unfold δ
  linear_combination e+g+2*j+(n:ℝ)*p 0^2*Z*hh
 have hf(t)(ht:t∈Icc 1 (A-1)):
   (∑U∈R.powersetCard t,F U)<=(#(R.powersetCard t):ℝ)*δ:=by
  have v {s:ℕ} (hs:s<=1101){P:Fam n} (hp:P⊆H) {y}
    (hy:(#P:ℝ)<=1100*powN n y):
    (∑U∈R.powersetCard t,if s<=(U∩unionV P).card then (1:ℝ) else 0)<=
     (#(R.powersetCard t):ℝ)*p y^s:=by
   apply L40_s3 _ (by omega) (by unfold p powN;positivity)
   have j:(t:ℝ)<=powN n (1/10000):=
    (Nat.cast_le.2 ((mem_Icc.1 ht).2.trans (Nat.sub_le _ _))).trans d
   have m:(n:ℝ)<=2*((#R+1-s:ℕ):ℝ):=by exact_mod_cast (show n<=2*(#R+1-s) by omega)
   have g:(powN n (1/10000))^10*powN n y=p y*n:=by
    unfold p powN
    rw[<-rpow_mul_natCast i.le,<-rpow_add i,<-rpow_add_one i.ne']
    congr 1;push_cast;ring
   have y':0<=powN n y:=by unfold powN;positivity
   have p':0<=p y:=by unfold p powN;positivity
   have z':0<=powN n (1/10000):=by linarith
   have f:=(L40_s6 u.ht.1 hp).trans (mul_le_mul hy d (by positivity) (by positivity))
   have a:=mul_le_mul f j (by positivity) (by positivity)
   linear_combination a+(powN n y*c+p y*m+g)/2
  unfold F δ
  rw[sum_add_distrib,sum_comm,mul_add,mul_left_comm _ (#H:ℝ)]
  refine add_le_add (v (y:=x) le_rfl (Subset.refl _) (hh.trans (by linarith[show (0:ℝ)<=#H by positivity]))) ?_
  rw[<-nsmul_eq_mul,<-sum_const]
  exact sum_le_sum fun V hv=>v (y:=0) (s:=2) (by decide) (filter_subset _ _) (by
   rw[powN,rpow_zero,mul_one];exact_mod_cast (u.ht.1.2.1 V hv).2)
 obtain ⟨hc,ho⟩:=L40_s2 u.profile.1.1 (u.profile.1.2.1.trans hm.symm)
 rw[hm] at hc
 have g:=sum_nonpos fun t ht=>ho t ht (fun U=>F U-δ)
  (by rw[sum_sub_distrib,sum_const,nsmul_eq_mul];exact sub_nonpos.mpr (hf t ht))
 rw[sum_comm] at g
 have q(U):0<=F U:=by unfold F;positivity
 have hK:((k-j:ℕ):ℝ)*δ<=eps n:=by
  refine le_trans ?_ he
  have dd:0<=δ:=by unfold δ p powN;positivity
  have:=u.hk.2.1
  gcongr;omega
 have hP(P)(hp:P∈C):
   1-eps n-(if admissS H P then (1:ℝ) else 0)<=
   ∑t∈Icc 1 (A-1),∑U∈P with #U=t,(F U-δ):=by
  simp only[C,shapes,bins,mem_filter] at hp
  obtain ⟨_,_,hp',hU⟩:=hp.1.2
  rw[sum_fiberwise_of_maps_to (fun U hU'=>mem_Icc.2 (hU U hU')),sum_sub_distrib,
   sum_const,nsmul_eq_mul,hp']
  split
  ·linarith[sum_nonneg (s:=P) fun U _=>q U]
  next hv=>
   unfold admissS at hv
   push Not at hv
   obtain ⟨U,hu,hv⟩:=hv
   have a:1<=F U:=by
    unfold F
    split
    ·exact le_add_of_nonneg_right (by positivity)
    next hx=>
     obtain ⟨V,hV,hv⟩:=hv (by omega)
     rw[zero_add]
     refine le_trans ?_ (single_le_sum (fun V _=>by positivity) hV)
     rw[if_pos (by omega)]
   linarith[single_le_sum (s:=P) (fun U _=>q U) hu]
 have e':=(sum_le_sum hP).trans g
 rw[sum_sub_distrib,sum_const,nsmul_eq_mul,sum_boole] at e'
 dsimp only
 rw[<-hc]
 exact ⟨by linarith only[e'],Nat.cast_le.2 (card_filter_le ..)⟩
lemma L40_s8:
  let z:=(#(matchings H j):ℝ)*multiplicity (n-A*j) (A-1) r
  (1-eps n)*z<=(#(sparseTrial A k H j r).C:ℝ)∧
   (#(sparseTrial A k H j r).C:ℝ)<=z:=by
 let C:=(sparseTrial A k H j r).C
 let S:=matchings H j
 let F:=fun D:Fam n=>(shapes (leftV D) (k-j) (A-1) r).filter (admissS H)
 have g(D)(hd:D∈S):#(leftV D)=n-A*j:=by
  obtain ⟨hs,hk,hp⟩:=mem_filter.1 hd
  rw[leftV,card_sdiff_of_subset (subset_univ _),card_fin,unionV,
   card_biUnion (show (D:Set (Block n)).PairwiseDisjoint id from hp)]
  have w:=sum_congr (s₁:=D) (f:=fun U=>(id U).card) (g:=fun _=>A) rfl
   fun U hu=>(u.ht.1.2.1 _ (mem_powerset.mp hs hu)).1
  rw[w];simp[hk,mul_comm]
 have hm:Set.MapsTo Prod.fst (↑C:Set (Item n)) ↑S:=fun _ hi=>(mem_filter.1 hi).2.1
 have he(D)(hd:D∈S):#{w∈C | w.1=D}=#(F D):=by
  have e:{w∈C | w.1=D}={D}×ˢ F D:=by
   ext ⟨E,P⟩
   simp[C,F,sparseTrial,tokens]
   grind
  simp[e]
 have a:(#C:ℝ)=∑D∈S,(#(F D):ℝ):=by
  rw[card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  exact sum_congr rfl fun D hd=>by rw[he D hd]
 dsimp only
 rw[a,<-nsmul_eq_mul,<-sum_const,mul_sum]
 exact ⟨sum_le_sum fun D hd=>(L40_s7 hn h u (g D hd)).1,
  sum_le_sum fun D hd=>(L40_s7 hn h u (g D hd)).2⟩
omit hn h u in
lemma L40_s9{M B:ℕ}(hm:M<=n)(hb:1<=B):
  (nu n B-nu M B)*n<=((n:ℝ)-M)*B*nu n B:=by
 have a(i)(h:M<=i)(hi:i<=n):
   i.choose B<=M.choose B+(i-M)*(n-1).choose (B-1):=by
  induction i,h using Nat.le_induction with
  | base=>simp
  | succ i hi' ih=>
   specialize ih (by omega)
   have t:=Nat.choose_le_choose (B-1) (show i<=n-1 by omega)
   rw[show i+1-M=i-M+1 by omega,add_mul,one_mul]
   have e:=Nat.choose_succ_succ i (B-1)
   simp only[Nat.succ_eq_add_one,Nat.sub_add_cancel hb] at e
   omega
 have b:(n.choose B:ℝ)*B=(n:ℝ)*(n-1).choose (B-1):=by
  norm_cast
  simpa using (show n.choose B*B.choose 1=n.choose 1*(n-1).choose (B-1) from Nat.choose_mul hb)
 have c:(n.choose B:ℝ)<=M.choose B+((n-M:ℕ):ℝ)*(n-1).choose (B-1):=by
  exact_mod_cast a n hm le_rfl
 rw[Nat.cast_sub hm] at c
 unfold nu
 linear_combination (n:ℝ)*(2:ℝ)^(-d B)*c-((n:ℝ)-M)*(2:ℝ)^(-d B)*b
set_option maxHeartbeats 1600000 in
lemma L40_s10:
  let B:=A-1
  let M:=n-A*j
  let T:=topCount M (k-j) B
  let z:=powN n (1/10000)
  (r B:ℝ)^2/nu M B<=T^2/nu n B+6*z^6∧
   (r B:ℝ)*n/pwr B<=z^2∧(edgesIn B r)^2/d n<=4*z^4:=by
 intro B M T z
 let b:=(r B:ℝ)
 let W:=nu n B
 let V:=nu M B
 let m:=nu n A
 obtain ⟨an,l,w,ha,da,hp,_⟩:=L40_s4 hn h
 obtain ⟨hu,hw,hj,_,hc⟩:=L40_s5 hn h u
 have hm:0< m:=by linarith
 have hn':0<(n:ℝ):=by linarith
 have oz:1<=z:=by linarith
 have pz:0<z:=by linarith
 have eb:1<=B:=by omega
 have hi:B∈Icc 1 B:=mem_Icc.2 ⟨eb,le_rfl⟩
 have hk:((k-j:ℕ):ℝ)<=n:=Nat.cast_le.2 (by have:=u.hk.2.1;omega)
 have a:b<=n:=by
  have i:=single_le_sum (fun t _=>Nat.zero_le (r t)) hi
  rw[u.profile.1.1] at i
  exact (Nat.cast_le.2 i).trans hk
 have pb:0<=b:=Nat.cast_nonneg _
 have pp:0< pwr B:=by unfold pwr;positivity
 have e:(n:ℝ)*m<=z^2*W:=by
  have p:m*A*pwr B=W*((n-B:ℕ):ℝ):=by
   have i:=congrArg (Nat.cast:ℕ->ℝ) (Nat.choose_succ_right_eq n B)
   rw[show B+1=A by omega,Nat.cast_mul,Nat.cast_mul] at i
   have r:-d A+(B:ℝ)=-d B:=by
    rw[show A=B+1 by omega,d,d,Nat.choose_succ_succ]
    simp
   unfold m W nu pwr
   rw[<-rpow_natCast,show ∀a b c e:ℝ,a*b*c*e=a*c*(b*e) by intros;ring,
    <-rpow_add (by norm_num:(0:ℝ)<2),r,i]
   ring
  have t:m*pwr B<=W*n:=by
   have i:(1:ℝ)<=A:=by exact_mod_cast (show 1<=A by omega)
   have v:0<=W:=by unfold W nu;positivity
   linear_combination p+W*(Nat.cast_le.2 (Nat.sub_le n B):((n-B:ℕ):ℝ)<=n)+m*pwr B*i
  apply le_of_mul_le_mul_right _ hn'
  linear_combination m*hp+z^2*t
 have f:0<W:=pos_of_mul_pos_right ((mul_pos hn' hm).trans_le e) (sq_nonneg z)
 have s:V<=W:=mul_le_mul_of_nonneg_right
  (Nat.cast_le.2 (Nat.choose_le_choose B (Nat.sub_le n (A*j)))) (by positivity)
 have v:(W-V)*n<=2*z^2*m*W:=by
  have t:(B:ℝ)<=z:=(Nat.cast_le.2 (Nat.sub_le _ _)).trans da
  have i:=mul_le_mul hj t (Nat.cast_nonneg B) (show 0<=2*z*m by positivity)
  linear_combination L40_s9 (Nat.sub_le n (A*j)) eb+W*i
 have g:W<=2*V:=by
  have h4:4*z^2<=z^10:=by linarith[hc,sq_nonneg z]
  have i:4*z^2*m<=n:=by linear_combination hw+m*h4
  apply le_of_mul_le_mul_right _ hn'
  linear_combination 2*v+W*i
 have pv:0<V:=by linarith
 have y:b^2*(W-V)<=4*z^6*V*W:=by
  have i:b^2<=(n:ℝ)^2:=pow_le_pow_left₀ pb a _
  have t:z^4<=z^6:=pow_le_pow_right₀ oz (by decide)
  have:=sub_nonneg.mpr s
  linear_combination (W-V)*i+(n:ℝ)*v+2*z^2*W*e+2*W*(mul_le_mul t g f.le (by positivity))
 have t:b-T<=z^4:=by
  refine le_trans (b:=(L n)^4) ?_ (pow_le_pow_left₀ (by linarith) (by linarith) 4)
  exact (le_abs_self _).trans ((single_le_sum (s:=Icc 1 B)
   (f:=fun i=>|(r i:ℝ)-(k-j:ℕ)*distSize B (zeta M (k-j) B) i|)
    (fun _ _=>abs_nonneg _) hi).trans u.profile.1.2.2.2.2)
 have r':b^2-T^2<=2*z^6*W:=by
  have i:b<=z^2*W:=by linear_combination a+e+(n:ℝ)*hu
  linear_combination sq_nonneg (b-T)+2*b*t+2*z^4*i
 refine ⟨?_,?_,?_⟩
 ·apply (div_le_iff₀ pv).2
  apply le_of_mul_le_mul_right _ f
  linear_combination y+V*r'-V*(div_mul_cancel₀ (T^2) f.ne')
 ·apply (div_le_iff₀ pp).2
  linear_combination hp+(n:ℝ)*a
 have i:edgesIn B r<=(n:ℝ)*z^2:=by
  calc
   _<=∑t∈Icc 1 B,(r t:ℝ)*z^2:=by
    refine sum_le_sum fun t ht=>mul_le_mul_of_nonneg_left ?_ (by positivity)
    have g:(t:ℝ)<=z:=(Nat.cast_le.2 ((mem_Icc.1 ht).2.trans (Nat.sub_le _ _))).trans da
    exact le_trans (by unfold d;exact_mod_cast Nat.choose_le_pow t 2)
     (pow_le_pow_left₀ (by positivity) g _)
   _<=_:=by
    rw[<-sum_mul,<-Nat.cast_sum,u.profile.1.1]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg z)
 have p:(n:ℝ)^2<=4*d n:=by rw[d,Nat.cast_choose_two];nlinarith only[an]
 have q:0<=edgesIn B r:=by unfold edgesIn d;positivity
 apply (div_le_iff₀ (by nlinarith only[p,hn']:0<d n)).2
 linear_combination pow_le_pow_left₀ q i 2+z^4*p
lemma L40_s11:
  let T:=sparseTrial A k H j r
  0<T.norm∧T.loss*T.cap<=eps n*T.norm:=by
 intro T
 let z:=powN n (1/10000)
 let p:=powN n (249/1000)
 have hp:0<(#(matchings H j):ℝ):=Nat.cast_pos.2 (card_pos.mpr (mem_filter.1 u.hj).2)
 have hm:0< multiplicity (n-A*j) (A-1) r:=
  by unfold multiplicity;positivity
 have ht:0<T.norm:=mul_pos (mul_pos hp hm) (exp_pos _)
 obtain ⟨a,l,w,_,_,_,e⟩:=L40_s4 hn h
 have o:1<=(n:ℝ):=by linarith
 have i:0<(n:ℝ):=by linarith
 have oz:1<=z:=by linarith
 have v:0<z:=by linarith
 have b:11<=z^10:=by linarith[le_self_pow₀ oz (by decide:10≠0)]
 have c:z^8<=p:=by
  unfold z p powN
  rw[<-rpow_mul_natCast i.le]
  exact rpow_le_rpow_of_exponent_le o (by norm_num)
 have g:thinT n=z^10*p:=by
  unfold z p thinT powN
  rw[<-rpow_mul_natCast i.le,<-rpow_add i]
  norm_num
 have d:powN n (1/10)<=p:=rpow_le_rpow_of_exponent_le o (by norm_num)
 have y:2*p+powN n (1/10)+z<=log T.norm:=by
  have hs:=(abs_le.1 u.profile.2).1
  have hv:=u.high
  unfold value Dscore at hv
  obtain ⟨ha,hb,hc⟩:=L40_s10 hn h u
  dsimp only[T,sparseTrial]
  rw[log_mul (mul_pos hp hm).ne' (exp_pos _).ne',log_mul hp.ne' hm.ne',log_exp]
  have hdiv(a b:ℝ):a/(2*b)=a/b/2:=by rw[mul_comm 2,div_mul_eq_div_div]
  simp only[hdiv] at hv ⊢
  have m {k:ℕ} (hk:k<=8):=(pow_le_pow_right₀ oz hk).trans c
  linarith[m (by decide:2<=8),m (by decide:4<=8),m (by decide:6<=8),le_self_pow₀ oz (by decide:8≠0),
   pow_le_pow_left₀ (show 0<=L n by linarith) (show L n<=z by linarith) 8,
   mul_le_mul_of_nonneg_right b (show 0<=p by unfold p powN;positivity)]
 have r:=(le_log_iff_exp_le ht).mp y
 rw[exp_add,exp_add] at r
 have f:0<=eps n:=div_nonneg (L11 n) (by norm_num)
 have a':1<=eps n*exp z:=le_trans e (mul_le_mul_of_nonneg_left
  (by linarith only[add_one_le_exp z]) f)
 refine ⟨ht,?_⟩
 change exp (2*p)*exp (powN n (1/10))<=eps n*T.norm
 linear_combination eps n*r+exp (2*p)*exp (powN n (1/10))*a'
end
theorem L40 (hn : cutoff ≤ n) (h : Sparse n A x) (u : ThinSetup n A k H j r) :
    (sparseTrial A k H j r).ScaleOK := by
 obtain ⟨p,q⟩:=L40_s11 hn h u
 obtain ⟨a,b⟩:=L40_s8 hn h u
 refine ⟨p,(Real.exp_pos _).le,(Real.exp_pos _).le,q,fun _ _=>(Real.exp_pos _).le,?_,?_⟩ <;>
  dsimp only[sparseTrial] <;> rw[Finset.sum_const,nsmul_eq_mul]
 ·rw[<-mul_assoc (1-eps n)]
  exact mul_le_mul_of_nonneg_right a (Real.exp_pos _).le
 exact mul_le_mul_of_nonneg_right b (Real.exp_pos _).le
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
theorem L41_aux1 (G : Graph n) {v w : Fin n} (h : v ≠ w) :
    ({v,w} : Block n) ∈ absent G Finset.univ ↔ ¬ G.Adj v w := by
  constructor
  · intro hv
    exact (Finset.mem_filter.mp hv).2 v (by simp) w (by simp)
  intro hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,Finset.card_pair h⟩,?_⟩
  intro a ha b hb
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact G.irrefl
  · exact hv
  · exact fun h => hv h.symm
  exact G.irrefl
theorem L41_aux2 (G : Graph n) (P : Fam n) :
    proper G P ↔ inside P ⊆ absent G Finset.univ := by
  constructor
  · intro hp U hu
    obtain ⟨V,hV,hU⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hU
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩,
      fun v hv w hw => hp V hV v (hs hv) w (hs hw)⟩
  intro hp V hV a ha b hb hab
  have hs : ({a,b} : Block n) ⊆ V := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  exact (L41_aux1 G hab.ne).mp (hp (Finset.mem_biUnion.mpr
    ⟨V,hV,Finset.mem_powersetCard.mpr ⟨hs,Finset.card_pair hab.ne⟩⟩)) hab
theorem L41_aux3 (R : Fam n) (hr : R ⊆ pairs Finset.univ) :
    ∃ G : Graph n, absent G Finset.univ = R := by
  let G : Graph n := {
    Adj := fun v w => v ≠ w ∧ ({v,w} : Block n) ∉ R
    symm := by
      constructor
      intro v w h
      exact ⟨h.1.symm,by rw [show ({w,v} : Block n) = {v,w} by ext; simp [or_comm]]; exact h.2⟩
    loopless := by constructor; exact fun _ h => h.1 rfl
  }
  refine ⟨G,?_⟩
  ext U
  by_cases hu : U ∈ pairs (Finset.univ : Block n)
  · obtain ⟨a,b,h,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hu).2
    rw [L41_aux1 G h]
    change (¬ (a ≠ b ∧ ({a,b} : Block n) ∉ R)) ↔ _
    simp [h]
  exact iff_of_false (fun h => hu (Finset.mem_filter.mp h).1) (fun h => hu (hr h))
theorem L41_aux4 (P : Fam n) : inside P ⊆ pairs Finset.univ := by
  intro U hu
  obtain ⟨V,_,hV⟩ := Finset.mem_biUnion.mp hu
  exact Finset.powersetCard_mono (Finset.subset_univ _) hV
theorem L41_aux5 (P : Fam n) :
    ((allG n).filter fun G => proper G P).card =
      2 ^ ((pairs (Finset.univ : Block n)).card - (inside P).card) := by
  let E := pairs (Finset.univ : Block n)
  let F := inside P
  have hf : F ⊆ E := L41_aux4 P
  rw [← Finset.card_sdiff_of_subset hf, ← Finset.card_powerset]
  refine Finset.card_bij (fun G _ => absent G Finset.univ \ F) ?_ ?_ ?_
  · intro G _
    exact Finset.mem_powerset.mpr fun e he => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1,(Finset.mem_sdiff.mp he).2⟩
  · intro G hG D hD he
    have hg := (L41_aux2 G P).mp (Finset.mem_filter.mp hG).2
    have hd := (L41_aux2 D P).mp (Finset.mem_filter.mp hD).2
    have he' : absent G Finset.univ = absent D Finset.univ := by
      rw [← Finset.sdiff_union_of_subset hg,← Finset.sdiff_union_of_subset hd]
      exact congrArg (fun B => B ∪ F) he
    ext a b
    by_cases h : a = b
    · subst b
      simp
    have hi := L41_aux1 G h
    rw [he',L41_aux1 D h] at hi
    exact not_iff_not.mp hi.symm
  intro R hr
  have hs := Finset.mem_powerset.mp hr
  have hu : R ∪ F ⊆ E := Finset.union_subset (hs.trans Finset.sdiff_subset) hf
  obtain ⟨G,hg⟩ := L41_aux3 _ hu
  refine ⟨G,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(L41_aux2 G P).mpr
    (by rw [hg]; exact Finset.subset_union_right)⟩,?_⟩
  rw [hg]
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun h => h.1.resolve_right h.2, fun h =>
    ⟨Or.inl h,(Finset.mem_sdiff.mp (hs h)).2⟩⟩
theorem L41_aux6 (P : Fam n) :
    (((allG n).filter fun G => proper G P).card : ℝ) =
      (Fintype.card (Graph n) : ℝ) * Real.exp (-((inside P).card : ℝ)*Real.log 2) := by
  have hz : Fintype.card (Graph n) = 2 ^ (pairs (Finset.univ : Block n)).card := by
    simpa [allG,proper,inside] using L41_aux5 (∅ : Fam n)
  rw [hz,L41_aux5,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    pow_sub₀ _ (by norm_num) (Finset.card_le_card (L41_aux4 P)),neg_mul,Real.exp_neg,
    Real.exp_nat_mul,Real.exp_log (by norm_num)]
theorem L41_aux7 {U V : Block n} (h : (U ∩ V).card ≤ 1) :
    Disjoint (pairs U) (pairs V) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  have h₁ := Finset.mem_powersetCard.mp he
  have h₂ := Finset.mem_powersetCard.mp hf
  have he' : e ⊆ U ∩ V := fun _ ha => Finset.mem_inter.mpr ⟨h₁.1 ha,h₂.1 ha⟩
  have ht := (Finset.card_le_card he').trans h
  rw [h₁.2] at ht
  omega
theorem L41_aux8 {H : Fam n} (hr : regular n A H) :
    ((inside H).card : ℝ) = H.card * d A := by
  have hd : (H : Set (Block n)).PairwiseDisjoint pairs :=
    fun U hu V hv hne => L41_aux7 (hr.2.2 U hu V hv hne)
  have he : (inside H).card = H.card * A.choose 2 := by
    rw [inside,Finset.card_biUnion hd]
    calc
      _ = ∑ _V ∈ H, A.choose 2 := Finset.sum_congr rfl fun V hV => by
          rw [pairs,Finset.card_powersetCard,(hr.2.1 V hV).1]
      _ = _ := by simp
  rw [he,Nat.cast_mul,d]
theorem L41_aux9 {P : Fam n} (h : admissS H P) :
    Disjoint (inside H) (inside P) := by
  rw [inside,inside,Finset.disjoint_biUnion_left]
  intro V hV
  rw [Finset.disjoint_biUnion_right]
  intro U hU
  apply L41_aux7
  refine le_trans (Finset.card_le_card ?_) ((h U hU).2 V hV)
  intro a ha
  obtain ⟨hv,hu⟩ := Finset.mem_inter.mp ha
  exact Finset.mem_inter.mpr ⟨hu,Finset.mem_biUnion.mpr
    ⟨V,Finset.mem_filter.mpr ⟨hV,Relation.ReflTransGen.refl⟩,hv⟩⟩
theorem L41_aux10 (P Q : Fam n) : inside (P ∪ Q) = inside P ∪ inside Q := by
  ext e
  simp only [inside, Finset.mem_biUnion,Finset.mem_union]
  grind
theorem L41_aux11 {P : Fam n} {R : Block n} {K c : ℕ}
    (hp : P ∈ shapes R K c r) :
    ((inside P).card : ℝ) = edgesIn c r := by
  obtain ⟨hd,_,_,ht,hr⟩ := L40_aux1 hp
  have he : (P : Set (Block n)).PairwiseDisjoint pairs := by
    intro U hu V hv hne
    apply L41_aux7
    rw [Finset.disjoint_iff_inter_eq_empty.mp (hd hu hv hne)]
    simp
  rw [inside,Finset.card_biUnion he,Nat.cast_sum]
  have hm : Set.MapsTo Finset.card (↑P : Set (Block n)) ↑(Finset.Icc 1 c) :=
    fun U hu => Finset.mem_Icc.mpr (ht U hu)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = ∑ _U ∈ P with _U.card = i, d i := by
      apply Finset.sum_congr rfl
      intro U hU
      rw [pairs,Finset.card_powersetCard,(Finset.mem_filter.mp hU).2,d]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,hr i hi]
theorem L41_aux12 (G : Graph n) (P Q : Fam n) :
    proper G (P ∪ Q) ↔ proper G P ∧ proper G Q := by
  unfold proper
  simp only [Finset.mem_union]
  grind
set_option maxHeartbeats 600000 in
theorem L41_aux13 (A : ℕ) (H P : Fam n) (R : Block n) (q h c : ℝ) :
    let B := A-1
    let w := fun G : Graph n => -q*smallY B R G + h*(edgeCount G - d n/2)
    let Z := fun G : Graph n => if proper G P then Real.exp (w G + c) else 0
    av (fibers A H) Z * pr n (fun G => family A G = H) =
      Real.exp (c-((inside (H ∪ P)).card : ℝ)*Real.log 2) * forcePhi A H P R q h := by
  let B := A-1
  let w := fun G : Graph n => -q*smallY B R G + h*(edgeCount G - d n/2)
  let Z := fun G : Graph n => if proper G P then Real.exp (w G + c) else 0
  let X := fun G : Graph n => if family A G = H then Real.exp (w G) else 0
  let D := (allG n).filter fun G => proper G (H ∪ P)
  have he : (∑ G ∈ fibers A H, Z G) = Real.exp c * ∑ G ∈ D, X G := by
    simp only [fibers,fiber,D,allG,Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro G _
    by_cases hh : family A G = H
    · have hp : proper G H := by
        rw [← hh]
        exact fun U hU => (Finset.mem_filter.mp hU).2.2
      simp [hh,X,Z,L41_aux12,hp,Real.exp_add,mul_comm]
    simp [hh,X]
  let N := (Fintype.card (Graph n) : ℝ)
  let E := ((inside (H ∪ P)).card : ℝ) * Real.log 2
  have hD : (D.card : ℝ) = N * Real.exp (-E) := by
    unfold E
    rw [← neg_mul]
    exact L41_aux6 _
  have ha : av (fibers A H) Z * ((fibers A H).card : ℝ) = ∑ G ∈ fibers A H, Z G := by
    by_cases hh : (fibers A H).Nonempty
    · exact div_mul_cancel₀ _ (Nat.cast_pos.mpr (Finset.card_pos.mpr hh)).ne'
    simp [Finset.not_nonempty_iff_eq_empty.mp hh]
  have hw : pr n (fun G => family A G = H) = ((fibers A H).card : ℝ) / N := by
    unfold pr fibers fiber N
    congr 3
  change av (fibers A H) Z * pr n (fun G => family A G = H) =
    Real.exp (c-E) * ((∑ G ∈ D, X G) / D.card)
  rw [hw,← mul_div_assoc,ha,he,hD,sub_eq_add_neg,Real.exp_add]
  have hn : 0 < N := by unfold N; positivity
  field_simp
set_option maxHeartbeats 700000 in
theorem L41_aux14 (hr : regular n A H) (P : Fam n) (q h s μ F V : ℝ)
    (hf : F = ((inside (H ∪ P)).card : ℝ)) :
    let w := fun G : Graph n => -q*(smallY (A-1) (leftV H) G + A*μ - V) +
      h*(edgeCount G - d n/2)
    let Y := fun G => if proper G P then Real.exp (s*w G) else 0
    let p := pr n (fun G => family A G = H) /
      (Real.exp (-μ) * (2 : ℝ)^(-(H.card : ℝ)*d A))
    let r := s*q
    p * av (fibers A H) Y =
      Real.exp (μ - r*(A*μ-V) - (F - (inside H).card)*Real.log 2) *
        forcePhi A H P (leftV H) (s*q) (s*h) := by
  let w := fun G : Graph n => -q*(smallY (A-1) (leftV H) G + A*μ - V) +
    h*(edgeCount G - d n/2)
  let c := -(s*q)*(A*μ-V)
  have he := L41_aux13 A H P (leftV H) (s*q) (s*h) c
  have hw (G : Graph n) :
      -(s*q)*smallY (A-1) (leftV H) G + (s*h)*(edgeCount G - d n/2) + c = s*w G := by
    unfold c w
    ring
  simp only [hw] at he
  rw [← hf] at he
  dsimp only
  rw [div_mul_eq_mul_div,mul_comm _ (av _ _),he,Real.rpow_def_of_pos (by norm_num),
      ← Real.exp_add,div_eq_mul_inv,← Real.exp_neg,L41_aux8 hr]
  rw [mul_right_comm,← Real.exp_add]
  congr 2
  unfold c
  ring
set_option maxHeartbeats 900000 in
theorem L41_aux15 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) :
    let B := A-1
    let b := (r B : ℝ)
    let V := nu (leftV H).card B
    let f := edgesIn B r
    let q := b/V
    let h' := 2*(q*V*d B - f)/d n
    0 < V ∧ 0 ≤ q ∧ q*V = b ∧ q*nu n A ≤ (L n)^3 ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 2 → 0 ≤ s*q ∧ s*q ≤ (L n)^10 * powN n (-x) ∧
      |s*h'| ≤ (L n)^10/n) := by
  let B := A-1
  let b := (r B : ℝ)
  let V := nu (leftV H).card B
  let f := edgesIn B r
  let q := b/V
  let h' := 2*(q*V*d B - f)/d n
  have hL := (L36_aux2 hn).1
  have hL' : 0 < L n := by linarith only [hL]
  have hn' : (0 : ℝ) < n := by linarith only [(L36_aux1 hn).1]
  have hμ : 0 < nu n A := by linarith only [(L40_aux21 hn h).1]
  have hR : (leftV H).card ≤ n := by simpa using (leftV H).card_le_univ
  obtain ⟨hv,hv',_,_⟩ := L40_aux26 hn h u (le_refl _) hR
  have hv₀ : 0 < V := hv
  obtain ⟨_,hb,hf,hu,_,hd,hp⟩ := L40_aux27 hn h u
  have hb' : b ≤ n := hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  have hq : 0 ≤ q := div_nonneg hb₀ hv₀.le
  have hqv : q*V = b := div_mul_cancel₀ _ hv₀.ne'
  have hqμ : q*nu n A ≤ (L n)^3 := by
    apply le_of_mul_le_mul_right _ hv₀
    rw [mul_right_comm,hqv]
    exact (mul_le_mul_of_nonneg_right hb' hμ.le).trans hv'
  refine ⟨hv,hq,hqv,hqμ,?_⟩
  intro s hs hs'
  have hL₄ := pow_le_pow_right₀ (show 1 ≤ L n by linarith only [hL]) (by decide : 4 ≤ 10)
  have hL₃ := mul_le_mul_of_nonneg_right hL (pow_pos hL' 3).le
  have hL₂ := mul_le_mul_of_nonneg_right hL (sq_nonneg (L n))
  refine ⟨mul_nonneg hs hq,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hμ
    have he : powN n (-x) * nu n A = 1 := by
      rw [h.2.1,powN,powN,← Real.rpow_add hn',neg_add_cancel, Real.rpow_zero]
    change s*q*nu n A ≤ _
    rw [mul_assoc,mul_assoc,he,mul_one]
    linarith only [mul_le_mul hs' hqμ (mul_nonneg hq hμ.le) (by norm_num),hL₄,hL₃,pow_pos hL' 3]
  have ha := (L38_aux2 hn h).2.1
  have ha' : (B : ℝ) ≤ 3 * L n := by
    have hb₂ : (B : ℝ) ≤ A := Nat.cast_le.mpr (Nat.sub_le _ _)
    linarith only [ha,hb₂,hL]
  have hdb : d B ≤ 9 * (L n)^2 := by
    rw [d,Nat.cast_choose_two]
    nlinarith only [ha',show 0 ≤ (B : ℝ) by positivity,hL']
  have hbf := mul_le_mul hb' hdb (by unfold d; positivity) hn'.le
  have hfu : f ≤ (n : ℝ) * (3*L n) :=
    hu.trans (mul_le_mul_of_nonneg_left (by linarith only [ha,hL]) hn'.le)
  have hdiff : |q*V*d B-f| ≤ 10*n*(L n)^2 := by
    rw [hqv,abs_le]
    have hf' : 0 ≤ f := hf
    have hi := mul_le_mul_of_nonneg_left (show 3*L n ≤ 10*(L n)^2 by nlinarith only [hL]) hn'.le
    constructor <;> linarith only [hbf,hfu,hi,hf',mul_nonneg hb₀
      (show 0 ≤ d B by unfold d; positivity),mul_nonneg hn'.le (sq_nonneg (L n))]
  change |s*(2*(q*V*d B-f)/d n)| ≤ (L n)^10/n
  rw [abs_mul,abs_of_nonneg hs,abs_div,abs_of_nonneg hp.le,abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),← mul_div_assoc]
  apply (div_le_div_iff₀ hp hn').mpr
  have h₁ := mul_le_mul hs' hdiff (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right hd (sq_nonneg (L n))
  have h₃ : 160*(L n)^2 ≤ (L n)^10 := by
    linarith only [hL₄,hL₃,hL₂,sq_nonneg (L n)]
  linarith only [mul_le_mul_of_nonneg_right h₁ hn'.le,h₂,mul_le_mul_of_nonneg_right h₃ hp.le]
set_option maxHeartbeats 900000 in
theorem L41_aux16 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) :
    let B := A-1
    let R := (leftV H).card
    let M := n-A*j
    let b := (r B : ℝ)
    let V := nu R B
    let q := b/V
    let f := edgesIn B r
    q*((M : ℝ)-R) ≤ eps n/1000 ∧
    0 ≤ b^2/V - b^2/nu M B ∧ b^2/V - b^2/nu M B ≤ eps n/1000 ∧
    f*((inside H).card : ℝ)/d n ≤ eps n/1000 := by
  let B := A-1
  let R := (leftV H).card
  let M := n-A*j
  let b := (r B : ℝ)
  let V := nu R B
  let W := nu M B
  let q := b/V
  let f := edgesIn B r
  have hL := (L36_aux2 hn).1
  have hl : 1 ≤ L n := by linarith only [hL]
  have hl' : 0 < L n := by linarith only [hl]
  have hn' : (0 : ℝ) < n := by linarith only [(L36_aux1 hn).1]
  obtain ⟨hR,hrm,_,hgap⟩ := L40_aux25 hn h u
  obtain ⟨hw,_,hbM,_⟩ := L40_aux26 hn h u hrm (Nat.sub_le _ _)
  obtain ⟨hv,hq,hqv,hqμ,_⟩ := L41_aux15 hn h u
  obtain ⟨_,hbn,hf,hf',_,hd,hp⟩ := L40_aux27 hn h u
  obtain ⟨hμ,hμ',_,_,hz,he,he',_⟩ := L40_aux21 hn h
  have ha := (L38_aux2 hn h).2.1
  have ha' : (A : ℝ) ≤ 3*L n := by linarith only [ha,hL]
  have ha₀ : 0 ≤ (A : ℝ) := Nat.cast_nonneg _
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  have hv₀ : 0 < V := hv
  have hw₀ : 0 < W := hw
  have hq₀ : 0 ≤ q := hq
  have hq₁ : q*V = b := hqv
  have hq₂ : q*nu n A ≤ (L n)^3 := hqμ
  have hdm : 0 ≤ (M : ℝ)-R := sub_nonneg.mpr (Nat.cast_le.mpr hrm)
  have hq₃ : q*((M : ℝ)-R)*(L n)^4 ≤ 1 := by
    have h₁ := mul_le_mul_of_nonneg_left hgap hq₀
    have h₂ := mul_le_mul ha' hq₂ (mul_nonneg hq₀ (by linarith only [hμ])) (by positivity)
    have h₃ := mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ (L n)^4 * powN n (-1/750) by unfold powN; positivity)
    have h₄ : 6*(L n)^8 ≤ (L n)^40 := by
      linarith only [pow_le_pow_right₀ hl (by decide : 9 ≤ 40),
        mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (L n)^8),pow_pos hl' 8]
    have h₅ := mul_le_mul_of_nonneg_right h₄
      (show 0 ≤ powN n (-1/750) by unfold powN; positivity)
    change (M : ℝ)-R ≤ _ at hgap
    change q*((M : ℝ)-R) ≤ _ at h₁
    linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (L n)^4),h₃,h₅,hz]
  have hq₄ : 12*q*((M : ℝ)-R)*L n ≤ eps n / 1000 := by
    apply le_of_mul_le_mul_right _ (pow_pos hl' 2)
    have h₁ := mul_le_mul_of_nonneg_left hL (show 0 ≤ q*((M : ℝ)-R)*(L n)^3 from
      mul_nonneg (mul_nonneg hq₀ hdm) (pow_pos hl' _).le)
    linarith only [h₁,hq₃,he,mul_nonneg (mul_nonneg hq₀ hdm) (pow_pos hl' 3).le]
  have hVW : V ≤ W := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.choose_le_choose B hrm)) (by positivity)
  change q*((M : ℝ)-R) ≤ _ ∧ 0 ≤ b^2/V - b^2/W ∧ b^2/V - b^2/W ≤ _ ∧ _
  refine ⟨?_,sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg _) hv₀ hVW),?_,?_⟩
  · linarith only [hq₄,mul_le_mul_of_nonneg_left hL (mul_nonneg hq₀ hdm),mul_nonneg hq₀ hdm]
  · have hbm : B ≤ M := Nat.cast_le.mp (show (B : ℝ) ≤ M by
      change 4*(B : ℝ) ≤ M at hbM
      linarith only [hbM,show 0 ≤ (B : ℝ) by positivity])
    have h₁ : (W-V)*((M : ℝ)-B) ≤ ((M : ℝ)-R)*B*W := L40_aux23 hrm hbm
    have h₂ : (n : ℝ) ≤ 2*((M : ℝ)-B) := by
      have h₃ : (85 : ℝ)*n ≤ 100*M := by exact_mod_cast (L39_aux2 hn h u).1
      change 4*(B : ℝ) ≤ M at hbM
      linarith only [h₃,hbM,hn']
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hVW)
    have h₄ := mul_le_mul_of_nonneg_left (show (B : ℝ) ≤ 3*L n from
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ha') (mul_nonneg hdm hw₀.le)
    have h₅ : b*(W-V) ≤ 6*((M : ℝ)-R)*L n*W := by
      have h₅ := mul_le_mul_of_nonneg_right (show b ≤ n from hbn) (sub_nonneg.mpr hVW)
      linarith only [h₁,h₃,h₄,h₅]
    apply le_trans _ hq₄
    apply le_of_mul_le_mul_right _ hw₀
    have hu : b^2/V = q*b := by unfold q; ring
    rw [sub_mul,div_mul_cancel₀ _ hw₀.ne',hu]
    have h₆ := congrArg (fun z : ℝ => z*b) hq₁
    linarith only [h₆,mul_le_mul_of_nonneg_left h₅ hq₀,
      mul_nonneg (mul_nonneg (mul_nonneg hq₀ hdm) hl'.le) hw₀.le]
  · have hH : ((inside H).card : ℝ) ≤ 18*nu n A*(L n)^2 := by
      rw [L41_aux8 u.ht.1]
      have ha₂ : d A ≤ 9*(L n)^2 := by
        rw [d,Nat.cast_choose_two]
        nlinarith only [ha',ha₀,hl']
      linarith only [mul_le_mul u.ht.1.1 ha₂ (by unfold d; positivity)
        (by linarith only [hμ])]
    have h₁ := mul_le_mul (hf'.trans (mul_le_mul_of_nonneg_left ha' hn'.le)) hH
      (Nat.cast_nonneg _) (by positivity)
    have h₂ : 216000*(L n)^5 ≤ (L n)^40 := by
      linarith only [pow_le_pow_right₀ hl (by decide : 6 ≤ 40),
        mul_le_mul_of_nonneg_right hL (pow_pos hl' 5).le,pow_pos hl' 5]
    apply (div_le_iff₀ hp).mpr
    apply le_of_mul_le_mul_right _ (pow_pos hl' 2)
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (L n)),
      mul_le_mul_of_nonneg_right h₂ (mul_nonneg hn'.le (show 0 ≤ nu n A by linarith only [hμ])),
      mul_le_mul_of_nonneg_right hμ' hn'.le,hd,mul_le_mul_of_nonneg_right he hp.le]
theorem L41_aux17 (u : ThinSetup n A k H j r) {i : Item n}
    (hi : i ∈ (sparseTrial A k H j r).C) :
    let B := A-1
    let R := leftV H
    let M := n-A*j
    let P := i.2
    let b := (r B : ℝ)
    1 ≤ B → num P (fun U => U.card = B) = b ∧
    b - ((M : ℝ)-R.card) ≤ num P (fun U => U.card = B ∧ U ⊆ R) ∧
    num P (fun U => U.card = B ∧ U ⊆ R) ≤ b := by
  let B := A-1
  let R := leftV H
  let S := leftV i.1
  let P := i.2
  let T := P.filter fun U => U.card = B
  let Y := T.filter fun U => U ⊆ R
  let Z := T.filter fun U => ¬ U ⊆ R
  dsimp only
  intro hB
  obtain ⟨hd,hp,_⟩ := L39_aux3 hi
  have hT : T.card = r B := (L40_aux1 hp).2.2.2.2 B (Finset.mem_Icc.mpr ⟨hB,le_rfl⟩)
  have hS : S.card = n-A*j := L40_aux15 u.ht.1 hd
  have hR : R ⊆ S := by
    intro v hv
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨ha,fun hh => hb ?_⟩
    obtain ⟨U,hU,hv⟩ := Finset.mem_biUnion.mp hh
    exact Finset.mem_biUnion.mpr ⟨U,Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1 hU,hv⟩
  have hh : Z.card ≤ (S \ R).card := by
    have hv (U : Block n) (hu : U ∈ Z) : ∃ a ∈ U, a ∉ R := by
      have hw := (Finset.mem_filter.mp hu).2
      by_contra! he
      exact hw (fun a ha => he a ha)
    have hu (U : Block n) (hu : U ∈ Z) : U ∈ P :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
    have nh : Nonempty (Fin n) := by
      by_cases hn : 0 < n
      · exact ⟨⟨0,hn⟩⟩
      have := u.hk.1
      have := u.hk.2.1
      omega
    choose! a ha hb using hv
    apply Finset.card_le_card_of_injOn a
    · intro U hU
      exact Finset.mem_sdiff.mpr ⟨L40_aux2 hp (hu _ hU) (ha U hU),hb U hU⟩
    intro U hU V hV he
    by_contra hn
    exact Finset.disjoint_left.mp ((L40_aux1 hp).1 (hu _ hU) (hu _ hV) hn)
      (ha U hU) (by rw [he]; exact ha V hV)
  rw [Finset.card_sdiff_of_subset hR] at hh
  have hyz : Y.card + Z.card = T.card := Finset.card_filter_add_card_filter_not _
  have he : num P (fun U => U.card = B ∧ U ⊆ R) = (Y.card : ℝ) := by
    unfold num Y T
    congr 2
    ext; simp [and_assoc]
  have he' : num P (fun U => U.card = B) = (r B : ℝ) := by
    unfold num
    rw [← hT]
    unfold T
    congr 2
    ext; simp
  have ht : r B + R.card ≤ Y.card + (n-A*j) := by
    have := Finset.card_le_card hR
    omega
  have ht' : (r B : ℝ) + R.card ≤ (Y.card : ℝ) + ((n-A*j : ℕ) : ℝ) := by exact_mod_cast ht
  change _ ∧ _ ≤ num P (fun U => U.card = B ∧ U ⊆ R) ∧
    num P (fun U => U.card = B ∧ U ⊆ R) ≤ _
  rw [he]
  exact ⟨he',by change (r B : ℝ) - (((n-A*j : ℕ) : ℝ)-R.card) ≤ _; linarith only [ht'],
    Nat.cast_le.mpr (show Y.card ≤ r B by omega)⟩
set_option maxHeartbeats 1200000 in
theorem L41_aux18 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) (hp : PlantedPhi A x H k j r)
    {i : Item n} (hi : i ∈ (sparseTrial A k H j r).C)
    (Q : Fam n) (hQ : Q = ∅ ∨ ∃ v ∈ (sparseTrial A k H j r).C, v.2 = Q)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 2) :
    let P := i.2
    let B := A-1
    let R := leftV H
    let V := nu R.card B
    let f := edgesIn B r
    let b := (r B : ℝ)
    let q := b/V
    let h' := 2*(q*V*d B - f)/d n
    let w := fun G : Graph n => -q*(smallY B R G + A*nu n A - V) +
      h'*(edgeCount G - d n/2)
    let Z := fun G => if proper G (P ∪ Q) then Real.exp (s*w G) else 0
    let p := pr n (fun G => family A G = H) /
      (Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A))
    let cnt := num (P ∪ Q) (fun U => U.card = B ∧ U ⊆ R)
    let safe := num P (fun U => U.card = B) + num Q (fun U => U.card = B) - 2*bigJ B P Q
    let F := ((inside (H ∪ (P ∪ Q))).card : ℝ)
    let a := -(F - (inside H).card)*Real.log 2 - s*(f*F/d n) +
      s^2*(f^2/d n + b^2/V)/2 - s*q*cnt - safe*n/pwr B
    p * av (fibers A H) Z ≤ Real.exp (a + eps n/100) ∧
      (Q = ∅ → Real.exp (a - eps n/100) ≤ p * av (fibers A H) Z) := by
  let P := i.2
  let B := A-1
  let R := leftV H
  let V := nu R.card B
  let f := edgesIn B r
  let b := (r B : ℝ)
  let q := b/V
  let h' := 2*(q*V*d B - f)/d n
  let F := ((inside (H ∪ (P ∪ Q))).card : ℝ)
  obtain ⟨hv,hq,hqv,_,hr⟩ := L41_aux15 hn h u
  obtain ⟨ha,hb,hc⟩ := hr s hs hs'
  have hd : 0 < d n := (L40_aux27 hn h u).2.2.2.2.2.2
  have ht := hp (s*q) (s*h') ha hb hc i hi Q hQ
  have he := L41_aux14 u.ht.1 (P ∪ Q) q h' s (nu n A) F V rfl
  have h₁ : s*h'/2 - s*q*V*d B/d n = -s*f/d n := by
    unfold h'
    ring
  have h₂ : d n*(-s*f/d n)^2/2 + (s*q)^2*V/2 =
      s^2*(f^2/d n + b^2/V)/2 := by
    have hv' : 0 < V := hv
    unfold q
    field_simp
  let K := nu n A - s*q*(A*nu n A - V) - (F - (inside H).card)*Real.log 2
  have hK := (Real.exp_pos K).le
  dsimp only at ht ⊢
  rw [he]
  constructor
  · refine (mul_le_mul_of_nonneg_left ht.1 hK).trans ?_
    rw [← Real.exp_add]
    apply le_of_eq
    congr 1
    change K + (-nu n A + s*q*(A*nu n A - V) +
      (s*h'/2 - s*q*V*d B/d n)*F +
      d n*(s*h'/2 - s*q*V*d B/d n)^2/2 + (s*q)^2*V/2 - _ - _ + _) = _
    rw [h₁]
    unfold K
    linear_combination h₂
  intro hQ'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht.2 hQ') hK)
  rw [← Real.exp_add]
  apply le_of_eq
  congr 1
  change _ = K + (-nu n A + s*q*(A*nu n A - V) +
    (s*h'/2 - s*q*V*d B/d n)*F +
    d n*(s*h'/2 - s*q*V*d B/d n)^2/2 + (s*q)^2*V/2 - _ - _ - _)
  rw [h₁]
  unfold K
  linear_combination -h₂
theorem L41_aux19 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) :
    let B := A-1
    let V := nu (leftV H).card B
    let l := powN n (-248/1000)
    let C := powN n (249/1000)
    let f := edgesIn B r
    let b := (r B : ℝ)
    0 < l ∧ l ≤ 1 ∧
      l^2*(f^2/d n + b^2/V)/2 + 2 + (L n)^4 ≤ l*C ∧
      Real.exp (-((L n)^4)) ≤ eps n/100 := by
  let l := powN n (-248/1000)
  let b := (r (A-1) : ℝ)
  let V := nu (leftV H).card (A-1)
  let f := edgesIn (A-1) r
  have hl := (L36_aux2 hn).1
  have hl' : 1 ≤ L n := by linarith only [hl]
  have hL : 0 < L n := by linarith only [hl]
  have hn' := (L36_aux1 hn).1
  have hn₀ : (0 : ℝ) < n := by linarith only [hn']
  have hμ : 0 < nu n A := by linarith only [(L40_aux21 hn h).1]
  have hp : 0 < l := Real.rpow_pos_of_pos hn₀ _
  have hle : l ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn'.le (by norm_num)
  have he : l*powN n (249/1000) = powN n (1/1000) := by
    unfold l powN
    rw [← Real.rpow_add hn₀]
    norm_num
  have hx : l^2 * n ≤ nu n A := by
    unfold l powN
    rw [sq,← Real.rpow_add hn₀,← Real.rpow_add_one hn₀.ne',h.2.1]
    exact Real.rpow_le_rpow_of_exponent_le hn'.le (by linarith only [h.2.2.1])
  have hb : b ≤ n := (L40_aux27 hn h u).2.1
  have hv : 0 < V := (L41_aux15 hn h u).1
  have hq : b/V*nu n A ≤ (L n)^3 := (L41_aux15 hn h u).2.2.2.1
  have hq' : l^2*(b^2/V) ≤ (L n)^3 := by
    have hb' : 0 ≤ b := Nat.cast_nonneg _
    have hu := mul_le_mul_of_nonneg_left hb (sq_nonneg l)
    have hh := mul_le_mul_of_nonneg_left (hu.trans hx) (div_nonneg hb' hv.le)
    rw [show l^2*(b^2/V) = b/V*(l^2*b) by ring]
    exact hh.trans hq
  have hf : f^2/d n ≤ 40 * (L n)^2 := (L40_aux29 hn h u).1
  have h₁ := mul_le_mul (pow_le_one₀ (n := 2) hp.le hle) hf
    (div_nonneg (sq_nonneg _) (by unfold d; positivity)) (by norm_num)
  have hv' := (L40_aux21 hn h).2.2.2.2.2
  have hs := pow_le_pow_right₀ hl' (by decide : 5 ≤ 40)
  have ht := mul_le_mul_of_nonneg_right hl (pow_pos hL 4).le
  have hu := pow_le_pow_right₀ hl' (by decide : 3 ≤ 4)
  have hw := pow_le_pow_right₀ hl' (by decide : 2 ≤ 4)
  refine ⟨hp,hle,?_,?_⟩
  · change l^2*(f^2/d n + b^2/V)/2 + 2 + (L n)^4 ≤ l*_
    rw [he]
    linarith only [h₁,hq',hs,ht,hu,hw,one_le_pow₀ (n := 4) hl', L40_aux20 hn]
  rw [Real.exp_neg,inv_eq_one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have hi : 100*(L n)^2 ≤ Real.exp ((L n)^4) := by
    linarith only [hu,Real.add_one_le_exp ((L n)^4),sq_nonneg (L n),
      mul_le_mul_of_nonneg_right hl (sq_nonneg (L n))]
  linarith only [hv'.1,mul_le_mul_of_nonneg_left hi hv'.2.1.le]
set_option maxHeartbeats 1100000 in
theorem L41_aux20 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) (hp : PlantedPhi A x H k j r)
    {i : Item n} (hi : i ∈ (sparseTrial A k H j r).C)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 2) :
    let P := i.2
    let B := A-1
    let R := leftV H
    let V := nu R.card B
    let f := edgesIn B r
    let b := (r B : ℝ)
    let q := b/V
    let h' := 2*(q*V*d B - f)/d n
    let w := fun G : Graph n => -q*(smallY B R G + A*nu n A - V) +
      h'*(edgeCount G - d n/2)
    let Z := fun G => if proper G P then Real.exp (s*w G) else 0
    let p := pr n (fun G => family A G = H) /
      (Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A))
    let X := -f*Real.log 2 - f^2/(2*d n) - (b^2/nu (n-A*j) B)/2 - b*n/pwr B
    let Y := (s-1)^2*(f^2/d n + b^2/V)/2
    Real.exp (X+Y-eps n/20) ≤ p * av (fibers A H) Z ∧
      p * av (fibers A H) Z ≤ Real.exp (X+Y+eps n/20) := by
  let P := i.2
  let B := A-1
  let R := leftV H
  let V := nu R.card B
  let f := edgesIn B r
  let b := (r B : ℝ)
  let q := b/V
  let c := num P (fun U => U.card = B ∧ U ⊆ R)
  let F := ((inside H).card : ℝ)
  let M := n-A*j
  have hB := (L40_aux27 hn h u).1
  obtain ⟨hqgap,hlam,hlam',hf⟩ := L41_aux16 hn h u
  obtain ⟨hc,hl,hu⟩ := L41_aux17 u hi hB
  have hq : 0 ≤ q := (L41_aux15 hn h u).2.1
  obtain ⟨_,hsP,ha⟩ := L39_aux3 hi
  have hF : ((inside (H ∪ P)).card : ℝ) = F+f := by
    rw [L41_aux10, Finset.card_union_of_disjoint (L41_aux9 ha),Nat.cast_add,L41_aux11 hsP]
  have he : 0 < eps n := (L40_aux21 hn h).2.2.2.2.2.2.1
  have hJ : bigJ B P ∅ = 0 := by simp [bigJ,num]
  have hz : num (∅ : Fam n) (fun U => U.card = B) = 0 := by simp [num]
  obtain ⟨hu',hl'⟩ := L41_aux18 hn h u hp hi ∅ (Or.inl rfl) s hs hs'
  specialize hl' rfl
  change num P (fun U => U.card = B) = b at hc
  have hF' : ((inside (H ∪ i.2)).card : ℝ) = F+f := hF
  have hJ' : bigJ (A-1) i.2 ∅ = 0 := hJ
  have hz' : num (∅ : Fam n) (fun U => U.card = A-1) = 0 := hz
  have hc' : num i.2 (fun U => U.card = A-1) = b := hc
  simp only [Finset.union_empty,hF',hc',hz',hJ',mul_zero,add_zero,sub_zero] at hu' hl'
  have h₁ : s*q*(b-c) ≤ 2*(eps n/1000) := by
    rw [mul_assoc s q (b-c)]
    have hi : b-(((M : ℝ)-R.card)) ≤ c := hl
    have hj : q*(b-c) ≤ eps n/1000 :=
      (mul_le_mul_of_nonneg_left (by linarith only [hi] :
        b-c ≤ (M : ℝ)-R.card) hq).trans hqgap
    exact mul_le_mul hs' hj (mul_nonneg hq (sub_nonneg.mpr hu)) (by norm_num)
  have h₂ := mul_nonneg (mul_nonneg hs hq) (sub_nonneg.mpr (show c ≤ b from hu))
  have hf₀ : 0 ≤ f*F/d n := div_nonneg (mul_nonneg (L40_aux27 hn h u).2.2.1
    (Nat.cast_nonneg _)) (by unfold d; positivity)
  have h₃ := mul_le_mul hs' (show f*F/d n ≤ eps n/1000 from hf) hf₀ (by norm_num)
  have h₄ := mul_nonneg hs hf₀
  have h₅ : q*b = b^2/V := by unfold q; ring
  have h₆ := congrArg (fun x : ℝ => s * x) h₅
  have h₇ (a d : ℝ) : a/(2*d) = a/d/2 := by rw [mul_comm 2,div_mul_eq_div_div]
  dsimp only
  rw [h₇]
  constructor
  · refine le_trans ?_ hl'
    apply Real.exp_le_exp.mpr
    rw [show edgesIn (A-1) r * (F+f)/d n = f*F/d n + f^2/d n by unfold f; ring]
    linarith! only [h₂,h₃,h₆,hlam',he]
  refine hu'.trans ?_
  apply Real.exp_le_exp.mpr
  rw [show edgesIn (A-1) r * (F+f)/d n = f*F/d n + f^2/d n by unfold f; ring]
  linarith! only [h₁,h₄,h₆,hlam,he]
theorem L41_aux21 {α : Type} (D : Finset α) (V : α → Prop) (w : α → ℝ)
    (X Y C l p e : ℝ) (hl : 0 < l) (hp : 0 ≤ p) (hu : p ≤ 1+e/2)
    (he : 0 < e) (_he' : e ≤ 1/10000)
    (h₁ : Real.exp (X-e/20) ≤
      p * av D (fun a => if V a then Real.exp (w a) else 0))
    (h₂ : p * av D (fun a => if V a then Real.exp ((1+l)*w a) else 0) ≤
      Real.exp (X+Y+e/20))
    (h₃ : Real.exp (Y+e/20-l*C) ≤ e/100) :
    (1-e)*Real.exp X ≤ av D (fun a =>
      if V a ∧ Real.exp (w a) ≤ Real.exp C then Real.exp (w a) else 0) := by
  let Z := fun a => if V a ∧ Real.exp (w a) ≤ Real.exp C then Real.exp (w a) else 0
  have h₄ : av D (fun a => if V a then Real.exp (w a) else 0) ≤
      av D Z + Real.exp (-(l*C)) *
        av D (fun a => if V a then Real.exp ((1+l)*w a) else 0) := by
    unfold av
    rw [← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro a _
    by_cases hv : V a
    · rw [if_pos hv,if_pos hv]
      unfold Z
      split
      · exact le_add_of_nonneg_right (by positivity)
      rename_i hb
      have ht : C ≤ w a := by
        by_contra! ht
        exact hb ⟨hv,Real.exp_le_exp.mpr ht.le⟩
      rw [zero_add,← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ht hl.le])
    simp [hv,Z]
  have h₅ : Real.exp (-(l*C)) * Real.exp (X+Y+e/20) ≤ (e/100)*Real.exp X := by
    rw [← Real.exp_add,show -(l*C)+(X+Y+e/20) = (Y+e/20-l*C)+X by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
  have h₆ : (1-e/20)*Real.exp X ≤ Real.exp (X-e/20) := by
    rw [sub_eq_add_neg X,Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(e/20))) (Real.exp_pos X).le]
  have h₇ : 0 ≤ av D Z := by
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro a _
    unfold Z
    split <;> positivity
  have h₈ : (1-e/20-e/100)*Real.exp X ≤ (1+e/2)*av D Z := by
    linarith only [h₁,h₅,h₆,mul_le_mul_of_nonneg_left h₄ hp,
      mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-(l*C))).le,
      mul_le_mul_of_nonneg_right hu h₇]
  apply le_of_mul_le_mul_left _ (show 0 < 1+e/2 by positivity)
  rw [← mul_assoc]
  refine le_trans ?_ h₈
  exact mul_le_mul_of_nonneg_right (by nlinarith only [he,sq_nonneg e]) (Real.exp_pos _).le
set_option maxHeartbeats 800000 in
theorem L41_aux22 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) (hp : PlantedPhi A x H k j r)
    (hb : pr n (fun G => family A G = H) /
      (Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A)) ≤ 1+eps n/2) :
    (sparseTrial A k H j r).First (fibers A H) := by
  intro i hi
  let l := powN n (-248/1000)
  let B := A-1
  let R := leftV H
  let V := nu R.card B
  let f := edgesIn B r
  let b := (r B : ℝ)
  let q := b/V
  let h' := 2*(q*V*d B - f)/d n
  let w := fun G : Graph n => -q*(smallY B R G + A*nu n A - V) +
    h'*(edgeCount G - d n/2)
  let X := -f*Real.log 2 - f^2/(2*d n) - (b^2/nu (n-A*j) B)/2 - b*n/pwr B
  let Y := l^2*(f^2/d n + b^2/V)/2
  let C := powN n (249/1000)
  let p := pr n (fun G => family A G = H) /
      (Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A))
  obtain ⟨hl,hl',hc,he⟩ := L41_aux19 hn h u
  have hs := (L40_aux21 hn h).2.2.2.2.2.2
  have hz : 0 ≤ p := by unfold p pr; positivity
  have h₁ := (L41_aux20 hn h u hp hi 1 (by norm_num) (by norm_num)).1
  have h₂ := (L41_aux20 hn h u hp hi (1+l) (by unfold l; positivity)
    (by change l ≤ 1 at hl'; linarith only [hl'])).2
  refine L41_aux21 (fibers A H) (fun G => proper G i.2) w X Y C l p (eps n)
    hl hz hb hs.1 hs.2 ?_ ?_ ?_
  · simpa only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div,add_zero,one_mul] using h₁
  · simpa only [add_sub_cancel_left] using h₂
  · apply le_trans _ he
    apply Real.exp_le_exp.mpr
    change Y+2+(L n)^4 ≤ l*C at hc
    linarith only [hc,hs.2]
theorem L41_aux23 {α : Type} [DecidableEq α] (S U : Finset α) (hu : U ⊆ S)
    (P : Finset α → Prop) :
    num S.powerset (fun R => U ⊆ R ∧ P R) =
      (2 : ℝ)^(-(U.card : ℝ)) * num S.powerset (fun R => P (R ∪ U)) := by
  let X := S.powerset.filter fun R => P (R ∪ U)
  let Y := S.powerset.filter fun R => U ⊆ R ∧ P R
  have hc : X.card = (U.powerset ×ˢ Y).card := by
    refine Finset.card_bij' (fun R _ => (R ∩ U,R ∪ U))
      (fun a _ => (a.2 \ U) ∪ a.1) ?_ ?_ ?_ ?_
    · intro R hr
      obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset (Finset.mem_powerset.mp hr) hu),Finset.subset_union_right,hp⟩⟩
    · rintro ⟨B,R⟩ ha
      obtain ⟨hb,hr⟩ := Finset.mem_product.mp ha
      have hb' : B ⊆ U := Finset.mem_powerset.mp hb
      have hr' : R ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hr).1
      have hu' : U ⊆ R := (Finset.mem_filter.mp hr).2.1
      have he : (R \ U) ∪ B ∪ U = R := by
        ext a
        simp only [Finset.mem_union,Finset.mem_sdiff]
        have := @hu' a
        have := @hb' a
        tauto
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (Finset.sdiff_subset.trans hr') (hb'.trans hu)),?_⟩
      change P ((R \ U) ∪ B ∪ U)
      rw [he]
      exact (Finset.mem_filter.mp hr).2.2
    · intro R _
      ext a
      simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
      tauto
    rintro ⟨B,R⟩ ha
    obtain ⟨hb,hr⟩ := Finset.mem_product.mp ha
    have hb' : B ⊆ U := Finset.mem_powerset.mp hb
    have hu' : U ⊆ R := (Finset.mem_filter.mp hr).2.1
    apply Prod.ext <;> ext a <;> simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    all_goals
      have := @hu' a
      have := @hb' a
      tauto
  have he : num S.powerset (fun R => U ⊆ R ∧ P R) = (Y.card : ℝ) := by
    unfold num Y
    congr 2
    ext
    simp
  have hx : num S.powerset (fun R => P (R ∪ U)) = (X.card : ℝ) := by
    unfold num X
    congr 2
  rw [he,hx,hc,Finset.card_product,Finset.card_powerset,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),Real.rpow_natCast,
    ← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
theorem L41_aux24 {α : Type} [DecidableEq α] (S U : Finset α) (hu : U ⊆ S)
    (P : Finset α → Prop) (hp : ∀ R T, R ⊆ T → P T → P R) :
    num S.powerset (fun R => U ⊆ R ∧ P R) ≤
      (2 : ℝ)^(-(U.card : ℝ)) * num S.powerset P := by
  rw [L41_aux23 S U hu P]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [L7,L7]
  apply Finset.sum_le_sum
  intro R _
  by_cases h : P (R ∪ U)
  · rw [if_pos h,if_pos (hp R (R ∪ U) Finset.subset_union_left h)]
  rw [if_neg h]
  split <;> norm_num
set_option maxHeartbeats 800000 in
theorem L41_aux25 {α β : Type} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (T : Finset β) (E : β → Finset α) (he : ∀ U ∈ T, E U ⊆ S)
    (U : β) (hu : E U ⊆ S) :
    let N := fun D : Finset β => num S.powerset (fun R => ∀ V ∈ D, ¬ E V ⊆ R)
    let a := (2 : ℝ)^(-((E U).card : ℝ))
    let z := ∑ V ∈ T with ¬ Disjoint (E U) (E V), (2 : ℝ)^(-((E V \ E U).card : ℝ))
    (1-a)*N T ≤ N (insert U T) ∧ N (insert U T) ≤ (1-a + a*z)*N T := by
  let P := fun R => ∀ V ∈ T, ¬ E V ⊆ R
  let N := num S.powerset P
  let N' := num S.powerset (fun R => ∀ V ∈ insert U T, ¬ E V ⊆ R)
  let C := num S.powerset (fun R => E U ⊆ R ∧ P R)
  let a := (2 : ℝ)^(-((E U).card : ℝ))
  let D := T.filter fun V => ¬ Disjoint (E U) (E V)
  let b := fun V => (2 : ℝ)^(-((E V \ E U).card : ℝ))
  let B := fun V R => E V \ E U ⊆ R ∧ P R
  have hd (R Q) (hs : R ⊆ Q) (hq : P Q) : P R := fun V hv h => hq V hv (h.trans hs)
  have hc : N' + C = N := by
    unfold N' C N
    rw [L7,L7,L7,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro R _
    have hi : (∀ V ∈ insert U T, ¬ E V ⊆ R) ↔ ¬ E U ⊆ R ∧ P R := by
      simp [P]
    simp only [hi]
    by_cases h : E U ⊆ R <;> simp [h]
  have hm : C ≤ a * N := L41_aux24 S (E U) hu P hd
  have ht (V) (hv : V ∈ D) : num S.powerset (B V) ≤ b V * N :=
    L41_aux24 S _ (Finset.sdiff_subset.trans (he _ (Finset.mem_filter.mp hv).1)) P hd
  have hi : N ≤ num S.powerset (fun R => P (R ∪ E U)) +
      ∑ V ∈ D, num S.powerset (B V) := by
    unfold N
    simp only [L7]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro R _
    have hb (V) (_ : V ∈ D) : 0 ≤ @ite ℝ (B V R) (Classical.propDecidable _) 1 0 := by
      split <;> norm_num
    by_cases hr : P R
    · rw [if_pos hr]
      by_cases h : P (R ∪ E U)
      · rw [if_pos h]
        exact le_add_of_nonneg_right (Finset.sum_nonneg hb)
      rw [if_neg h,zero_add]
      unfold P at h
      push Not at h
      obtain ⟨V,hv,hv'⟩ := h
      have hj : V ∈ D := by
        refine Finset.mem_filter.mpr ⟨hv,fun h' => hr V hv ?_⟩
        exact fun e he' => (Finset.mem_union.mp (hv' he')).resolve_right
          (Finset.disjoint_left.mp h'.symm he')
      have hx : B V R := by
        refine ⟨?_,hr⟩
        intro e he'
        obtain ⟨he',hn⟩ := Finset.mem_sdiff.mp he'
        exact (Finset.mem_union.mp (hv' he')).resolve_right hn
      have hv' := Finset.single_le_sum hb hj
      rw [if_pos hx] at hv'
      exact hv'
    rw [if_neg hr]
    exact add_nonneg (by split <;> norm_num) (Finset.sum_nonneg hb)
  have hh := Finset.sum_le_sum ht
  rw [← Finset.sum_mul] at hh
  have he' : C = a * num S.powerset (fun R => P (R ∪ E U)) := L41_aux23 S (E U) hu P
  change (1-a)*N ≤ N' ∧ N' ≤ (1-a+a*(∑ V ∈ D, b V))*N
  have ha : 0 ≤ a := by unfold a; positivity
  constructor <;> linarith only [hc,hm,he',mul_le_mul_of_nonneg_left hi ha,
    mul_le_mul_of_nonneg_left hh ha]
theorem L41_aux26 {x y a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (_ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hl : (1-a)*x ≤ y) (hu : y ≤ (1-a+b)*x) :
    -a-2*a^2 ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x ≤ -a+b := by
  have h : 0 < 1-a := by linarith only [ha']
  have h₁ := Real.log_le_log (mul_pos h hx) hl
  rw [Real.log_mul h.ne' hx.ne'] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at h₂
  have h₃ : (1-a)⁻¹ ≤ 1+a+2*a^2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ h).mpr
    linarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg a)]
  have h₄ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h₄
  exact ⟨by linarith only [h₁,h₂,h₃], by linarith only [h₄,(div_le_iff₀ hx).mpr hu]⟩
theorem L41_aux27 (S T : Fam n) (E : Block n → Fam n)
    (hne : ∀ U ∈ T, (E U).Nonempty) :
    0 < num S.powerset (fun R => ∀ V ∈ T, ¬ E V ⊆ R) := by
  apply Nat.cast_pos.mpr
  apply Finset.card_pos.mpr
  refine ⟨∅,?_⟩
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.empty_subset _,?_⟩
  intro U hu hh
  obtain ⟨e,he⟩ := hne U hu
  exact Finset.notMem_empty e (hh he)
theorem L41_aux28 {α : Type} (E : Finset α) (he : E.Nonempty) :
    (2 : ℝ)^(-(E.card : ℝ)) ≤ 1/2 := by
  have ht : (1 : ℝ) ≤ E.card := by exact_mod_cast Finset.card_pos.mpr he
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),inv_eq_one_div]
  have h₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ht
  rw [Real.rpow_one] at h₂
  exact one_div_le_one_div_of_le (by norm_num) h₂
set_option maxHeartbeats 900000 in
theorem L41_aux29 (S T : Fam n) (E : Block n → Fam n)
    (he : ∀ U ∈ T, E U ⊆ S) (hne : ∀ U ∈ T, (E U).Nonempty) (D : Fam n) (hd : D ⊆ T) :
    let N := fun F : Fam n => num S.powerset (fun R => ∀ V ∈ F, ¬ E V ⊆ R)
    let w := fun U => (2 : ℝ)^(-((E U).card : ℝ))
    let b := fun U => w U * (∑ V ∈ T with V ≠ U ∧ ¬ Disjoint (E U) (E V),
      (2 : ℝ)^(-((E V \ E U).card : ℝ)))
    let v := Real.log (N D) - Real.log ((2 : ℝ)^S.card)
    (-(∑ U ∈ D, w U)-2*(∑ U ∈ D, (w U)^2) ≤ v ∧
      v ≤ -(∑ U ∈ D, w U)+(∑ U ∈ D, b U)) := by
  let N := fun F : Fam n => num S.powerset (fun R => ∀ V ∈ F, ¬ E V ⊆ R)
  let w := fun U => (2 : ℝ)^(-((E U).card : ℝ))
  let b := fun U => w U * (∑ V ∈ T with V ≠ U ∧ ¬ Disjoint (E U) (E V),
      (2 : ℝ)^(-((E V \ E U).card : ℝ)))
  dsimp only
  induction D using Finset.induction_on with
  | empty =>
    simp [num,Finset.card_powerset]
  | @insert U D hu ih =>
    have hU := hd (Finset.mem_insert_self _ _)
    have hD := (Finset.subset_insert U D).trans hd
    obtain ⟨hl,hg⟩ := L41_aux25 S D E (fun V hv => he V (hD hv)) U (he U hU)
    have hw : 0 ≤ w U := by unfold w; positivity
    have h₁ : 0 < N D := L41_aux27 _ _ _ (fun V hv => hne V (hD hv))
    have h₂ : 0 < N (insert U D) := L41_aux27 _ _ _ (fun V hv => hne V (hd hv))
    have hz : w U * (∑ V ∈ D with ¬ Disjoint (E U) (E V),
        (2 : ℝ)^(-((E V \ E U).card : ℝ))) ≤ b U := by
      apply mul_le_mul_of_nonneg_left _ hw
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      intro V hv
      obtain ⟨hv,hh⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hD hv,fun h => hu (h ▸ hv),hh⟩
    have ht : N (insert U D) ≤ (1-w U+b U)*N D :=
      hg.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hz) h₁.le)
    have hh := L41_aux26 h₁ h₂ hw (L41_aux28 _ (hne _ hU)) hl ht
    have hi := ih hD
    simp only [Finset.sum_insert hu]
    constructor <;> linarith! only [hh.1,hh.2,hi.1,hi.2]
theorem L41_aux30 (S T : Fam n) (E : Block n → Fam n)
    (he : ∀ U ∈ T, E U ⊆ S) (hne : ∀ U ∈ T, (E U).Nonempty) :
    let a := ∑ U ∈ T, (2 : ℝ)^(-((E U).card : ℝ))
    let sqs := ∑ U ∈ T, ((2 : ℝ)^(-((E U).card : ℝ)))^2
    let adj := ∑ U ∈ T, (2 : ℝ)^(-((E U).card : ℝ)) *
      (∑ V ∈ T with V ≠ U ∧ ¬ Disjoint (E U) (E V), (2 : ℝ)^(-((E V \ E U).card : ℝ)))
    let v := Real.log (((S.powerset.filter fun R => ∀ U ∈ T, ¬ E U ⊆ R).card : ℝ) /
      (2 : ℝ)^S.card)
    (-a-2*sqs ≤ v ∧ v ≤ -a+adj) := by
  have hh := L41_aux29 S T E he hne T (fun _ hv => hv)
  have hc : num S.powerset (fun R => ∀ V ∈ T, ¬ E V ⊆ R) =
      ((S.powerset.filter fun R => ∀ V ∈ T, ¬ E V ⊆ R).card : ℝ) := by
    unfold num
    congr 2
    ext; simp
  dsimp only
  rw [← hc,Real.log_div (L41_aux27 S T E hne).ne' (by positivity)]
  exact hh
theorem L41_aux31 (G : Graph n) (U : Block n) :
    indep G U ↔ pairs U ⊆ absent G Finset.univ := by
  simpa [proper,inside] using L41_aux2 G {U}
set_option maxHeartbeats 1000000 in
theorem L41_aux32 (hr : regular n A H) :
    let F := inside H
    let D := pairs (Finset.univ : Block n) \ F
    let T := (Finset.univ : Block n).powersetCard A \ H
    let C := D.powerset.filter fun R => ∀ U ∈ T, ¬ (pairs U \ F) ⊆ R
    pr n (fun G => family A G = H) /
      (Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A)) =
      ((C.card : ℝ)/(2 : ℝ)^D.card) * Real.exp (nu n A) := by
  let F := inside H
  let D := pairs (Finset.univ : Block n) \ F
  let T := (Finset.univ : Block n).powersetCard A \ H
  let C := D.powerset.filter fun R => ∀ U ∈ T, ¬ (pairs U \ F) ⊆ R
  have hf : F ⊆ pairs Finset.univ := L41_aux4 H
  have hg (G : Graph n) (hG : G ∈ fibers A H) : F ⊆ absent G Finset.univ := by
    apply (L41_aux2 G H).mp
    have he : family A G = H := by
      simpa only [fibers,fiber,Finset.mem_filter, Finset.mem_univ,true_and] using hG
    rw [← he]
    exact fun U hu => (Finset.mem_filter.mp hu).2.2
  have hc : (fibers A H).card = C.card := by
    refine Finset.card_bij (fun G _ => absent G Finset.univ \ F) ?_ ?_ ?_
    · intro G hG
      have he : family A G = H := by
        simpa only [fibers,fiber,Finset.mem_filter, Finset.mem_univ,true_and] using hG
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩
      · exact fun e he => Finset.mem_sdiff.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1,(Finset.mem_sdiff.mp he).2⟩
      intro U hu hU
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hu
      apply hb
      rw [← he]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_powersetCard.mp ha).2,
        (L41_aux31 G U).mpr ?_⟩
      intro e h'
      by_cases h : e ∈ F
      · exact hg G hG h
      exact (Finset.mem_sdiff.mp (hU (Finset.mem_sdiff.mpr ⟨h',h⟩))).1
    · intro G hG K hK he
      have ha : absent G Finset.univ = absent K Finset.univ := by
        rw [← Finset.sdiff_union_of_subset (hg G hG),← Finset.sdiff_union_of_subset (hg K hK)]
        exact congrArg (fun B => B ∪ F) he
      ext a b
      by_cases h : a = b
      · subst b; simp
      have hi := L41_aux1 G h
      rw [ha,L41_aux1 K h] at hi
      exact not_iff_not.mp hi.symm
    intro R hR
    obtain ⟨hR,hT⟩ := Finset.mem_filter.mp hR
    have hs := Finset.mem_powerset.mp hR
    have hu : R ∪ F ⊆ pairs Finset.univ := Finset.union_subset (hs.trans Finset.sdiff_subset) hf
    obtain ⟨G,hg'⟩ := L41_aux3 _ hu
    refine ⟨G,?_,?_⟩
    · simp only [fibers,fiber,Finset.mem_filter,Finset.mem_univ,true_and]
      ext U
      simp only [family,Finset.mem_filter,Finset.mem_univ,true_and,L41_aux31,hg']
      constructor
      · rintro ⟨hh,he⟩
        by_contra hn
        apply hT U (Finset.mem_sdiff.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hh⟩,hn⟩)
        intro e he'
        obtain ⟨he',hne⟩ := Finset.mem_sdiff.mp he'
        exact (Finset.mem_union.mp (he he')).resolve_right hne
      intro hU
      exact ⟨(hr.2.1 _ hU).1,fun e he =>
        Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨U,hU,he⟩))⟩
    rw [hg']
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_right h.2, fun h =>
      ⟨Or.inl h,(Finset.mem_sdiff.mp (hs h)).2⟩⟩
  have hz : (Fintype.card (Graph n) : ℝ) * (2 : ℝ)^(-(H.card : ℝ)*d A) =
      (2 : ℝ)^D.card := by
    have hu := L41_aux6 H
    rw [L41_aux5,← Finset.card_sdiff_of_subset hf,Nat.cast_pow,Nat.cast_ofNat, L41_aux8 hr] at hu
    rw [Real.rpow_def_of_pos (by norm_num)]
    convert hu.symm using 2
    congr 1
    ring
  have hw : pr n (fun G => family A G = H) = (C.card : ℝ) / Fintype.card (Graph n) := by
    rw [← hc]
    unfold pr fibers fiber
    congr 3
  dsimp only
  rw [hw, Real.exp_neg]
  change _ = ((C.card : ℝ)/(2 : ℝ)^D.card) * _
  rw [← hz]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring
theorem L41_aux33 {α β : Type} (S : Finset α) (T : Finset β)
    (w : α → ℝ) (v : β → ℝ) (g : β → α)
    (hv : ∀ a ∈ T, 0 ≤ v a)
    (h : ∀ U ∈ S, ∃ a ∈ T, g a = U ∧ w U ≤ v a) :
    (∑ U ∈ S, w U) ≤ ∑ a ∈ T, v a := by
  have hh (U) (hu : U ∈ S) : w U ≤ ∑ a ∈ T, if g a = U then v a else 0 := by
    obtain ⟨a,ha,hg,he⟩ := h U hu
    have h₁ (b) (hb : b ∈ T) : 0 ≤ if g b = U then v b else 0 := by
      split
      · exact hv b hb
      exact le_rfl
    exact he.trans ((le_of_eq (if_pos hg).symm).trans (Finset.single_le_sum h₁ ha))
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.sum_ite_eq]
  split
  · exact le_rfl
  exact hv a ha
theorem L41_aux34 {α β : Type} (S : Finset α) (T : Finset β)
    (w : α → ℝ) (p : β → α → Prop) [∀ a, DecidablePred (p a)] (z : ℝ)
    (hw : ∀ U ∈ S, 0 ≤ w U)
    (h : ∀ U ∈ S, ∃ a ∈ T, p a U)
    (hb : ∀ a ∈ T, (∑ U ∈ S with p a U, w U) ≤ z) :
    (∑ U ∈ S, w U) ≤ T.card * z := by
  have hh (U) (hu : U ∈ S) : w U ≤ ∑ a ∈ T, if p a U then w U else 0 := by
    obtain ⟨a,ha,hg⟩ := h U hu
    have h₁ (b) (_ : b ∈ T) : 0 ≤ if p b U then w U else 0 := by
      split
      · exact hw U hu
      exact le_rfl
    exact (le_of_eq (if_pos hg).symm).trans (Finset.single_le_sum h₁ ha)
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_comm,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun a ha => by rw [← Finset.sum_filter]; exact hb a ha
set_option maxHeartbeats 600000 in
theorem L41_aux35 (hn : cutoff ≤ n) (h : Sparse n A x) :
    2^1102 ≤ (L n)^15 ∧ 10000000 ≤ (A : ℝ) ∧
    2*(A : ℝ) ≤ n ∧ 2200 * (A : ℝ)^2 * (2 : ℝ)^(45/100*(A : ℝ)) ≤ n ∧
    (A : ℝ)*n ≤ (2 : ℝ)^(75/100*(A : ℝ)-1101) := by
  obtain ⟨hp,hl⟩ := L36_aux1 hn
  have hn' : (0 : ℝ) < n := by linarith only [hp]
  have hL := (L36_aux2 hn).1
  have hL' : 1 ≤ L n := by linarith only [hL]
  obtain ⟨ha,hb,he,_,_⟩ := L38_aux2 hn h
  have ha' : 0 < (A : ℝ) := by linarith only [hL,ha]
  have h₂ := Real.log_two_gt_d9
  have h₃ := Real.log_two_lt_d9
  have hc : Real.log A ≤ L n / 100 := by
    have ht := Real.log_le_log ha' (show (A : ℝ) ≤ L n * 3 by linarith only [hL,hb])
    rw [Real.log_mul (by linarith only [hL] : L n ≠ 0) (by norm_num)] at ht
    linarith only [ht,(L36_aux2 hn).2.2.1,hL,Real.log_le_self (by norm_num : (0 : ℝ) ≤ 3)]
  have h₄ : Real.log n ≤ L n := by nlinarith only [he,hL,h₃]
  have h₅ : 65/100 * L n ≤ Real.log n := by nlinarith only [he,hL,h₂]
  refine ⟨?_,by linarith only [ha,hL],?_,?_,?_⟩
  · refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by decide : 1102 ≤ 75*15)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (le_trans (by norm_num) hL) 15
  · have hb' := pow_le_pow_right₀ hL' (by decide : 2 ≤ 40)
    nlinarith only [hb,hL,hb',(L40_aux21 hn h).2.2.2.1]
  · apply (Real.log_le_log_iff (by positivity) hn').mp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_rpow (by norm_num)]
    push_cast
    nlinarith only [h₃,hc,hb,h₅,hL,ha',Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2200)]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul ha'.ne' hn'.ne', Real.log_rpow (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ Real.log 2 by linarith only [h₂]),
    he,h₅,hL,hc,h₃]
theorem L41_aux36 (hn : cutoff ≤ n) (h : Sparse n A x) {l t : ℕ}
    (hl : l ≤ A) (ht : t ≤ l) :
    (n.choose (l-t) : ℝ) * (n : ℝ)^t ≤ (n.choose l : ℝ) * (2*(A : ℝ))^t := by
  have ha := (L41_aux35 hn h).2.2.1
  have han := (L36_aux4 hn h).2.1
  induction t with
  | zero => simp
  | succ t ih =>
    let a := l-(t+1)
    have h₁ : l-t = a+1 := by unfold a; omega
    have h₂ : a+1 ≤ A := by unfold a; omega
    have hi : (a : ℝ)+1 ≤ A := by exact_mod_cast h₂
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n a)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_succ] at he
    have hh : (n.choose a : ℝ)*n ≤ n.choose (a+1) * (2*(A : ℝ)) := by
      have hu := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (n.choose (a+1)))
      have hv := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ 2*((n : ℝ)-a) by
        linarith only [ha,hi]) (Nat.cast_nonneg (n.choose a))
      linarith only [he,hu,hv]
    have h₃ := ih (by omega)
    rw [h₁] at h₃
    rw [pow_succ,pow_succ]
    change (n.choose a : ℝ) * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n : ℝ)^t),
      mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 2*(A : ℝ))]
set_option maxHeartbeats 600000 in
theorem L41_aux37 (hn : cutoff ≤ n) (h : Sparse n A x) {l t : ℕ}
    (hl : l ≤ A) (ht : t ≤ l) (ht' : 2 ≤ t) (D : Block n) (hd : D.card ≤ 1100*A) :
    (D.card.choose t : ℝ) * (2 * (n.choose (l-t) : ℝ)) *
      (2 : ℝ)^(1 + 45/100*(A : ℝ)*((t : ℝ)-2)) ≤
      (n.choose l : ℝ) * ((L n)^6/(n : ℝ)^2) := by
  let b := 2200*(A : ℝ)^2
  let z := (2 : ℝ)^(45/100*(A : ℝ))
  have hn0 : (0 : ℝ) < n := by linarith only [(L36_aux1 hn).1]
  have hz : b*z ≤ n := (L41_aux35 hn h).2.2.2.1
  have hz₀ : 0 < z := by unfold z; positivity
  have hb₀ : 0 ≤ b := by unfold b; positivity
  have hL := (L36_aux2 hn).1
  have hl' : 0 < L n := by linarith only [hL]
  have ha := (L38_aux2 hn h).2.1
  have hb : 4 * b^2 ≤ (L n)^6 := by
    have ha' := pow_le_pow_left₀ (Nat.cast_nonneg A) ha 4
    have hh := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (L n)^4)
    have h₁ := pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ L n) (by decide : 5 ≤ 6)
    unfold b
    linarith only [ha',hh,h₁,pow_pos hl' 4]
  have hd' : (D.card.choose t : ℝ) ≤ (1100*(A : ℝ))^t := by
    exact_mod_cast (Nat.choose_le_pow D.card t).trans (Nat.pow_le_pow_left hd t)
  have hh := L41_aux36 hn h hl ht
  have hw : (D.card.choose t : ℝ) * (n.choose (l-t) : ℝ) * (n : ℝ)^t ≤
      (n.choose l : ℝ) * b^t := by
    have hw' := mul_le_mul hd' hh (by positivity) (by positivity)
    rw [show b = (1100*(A : ℝ))*(2*A) by unfold b; ring,mul_pow]
    linarith only [hw']
  have he : (2 : ℝ)^(1 + 45/100*(A : ℝ)*((t : ℝ)-2)) = 2*z^(t-2) := by
    unfold z
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),Real.rpow_one,← Real.rpow_mul_natCast
      (by norm_num : (0 : ℝ) ≤ 2),Nat.cast_sub ht',Nat.cast_ofNat]
  have hu : 4*b^t*z^(t-2) ≤ (L n)^6 * (n : ℝ)^(t-2) := by
    have hw' := mul_le_mul hb (pow_le_pow_left₀ (mul_nonneg hb₀ hz₀.le) hz (t-2))
      (by positivity) (by positivity)
    rw [mul_pow b z] at hw'
    have hi : b^t = b^2 * b^(t-2) := by rw [← pow_add, Nat.add_sub_of_le ht']
    rw [hi]
    linarith only [hw']
  rw [he,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (pow_pos hn0 (t-2))
  rw [mul_assoc _ ((n : ℝ)^2),← pow_add,Nat.add_sub_of_le ht']
  linarith only [mul_le_mul_of_nonneg_right hw (pow_pos hz₀ (t-2)).le,
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (n.choose l))]
set_option maxHeartbeats 800000 in
theorem L41_aux38 (hn : cutoff ≤ n) (h : Sparse n A x)
    {l : ℕ} (hl : 1 ≤ l) (ha : 4*l ≤ A) :
    (A.choose l : ℝ) * (n.choose l : ℝ) *
      (2 : ℝ)^(-((l : ℝ)*((A : ℝ)-l-1100))) ≤ (L n)^20 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by linarith only [(L36_aux1 hn).1]
  have hL := (L36_aux2 hn).1
  have hl' : 1 ≤ L n := by linarith only [hL]
  have hL' : 0 < L n := by linarith only [hL]
  have hA := (L38_aux2 hn h).2.1
  have ha' : 4*(l : ℝ) ≤ A := by exact_mod_cast ha
  have hl'₀ : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hu := (L41_aux35 hn h).2.2.2.2
  have hv := pow_le_pow_left₀ (show 0 ≤ (A : ℝ)*n by positivity) hu (l-1)
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    Nat.cast_sub hl,Nat.cast_one] at hv
  have hh : (n : ℝ)^2 ≤ 2*(L n)^2 * (2 : ℝ)^(A : ℝ) := by
    have ht : pwr (A-1) ≤ (2 : ℝ)^(A : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    exact (L40_aux22 hn h).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have he : (A : ℝ)*n * n ≤ (L n)^20 * (2 : ℝ)^((A : ℝ)-1101) := by
    have hz : (2 : ℝ)^(1101 : ℕ) ≤ (L n)^15 :=
      (pow_le_pow_right₀ (by norm_num) (by decide : 1101 ≤ 1102)).trans (L41_aux35 hn h).1
    have hx : 2*(A : ℝ)*(L n)^2 * 2^1101 ≤ (L n)^20 := by
      have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul hA hz
        (by positivity) (by linarith only [hL])) (sq_nonneg (L n))
      linarith only [h₁,mul_le_mul_of_nonneg_right hL (pow_pos hL' 18).le,
        pow_le_pow_right₀ hl' (by decide : 19 ≤ 20),pow_pos hL' 18]
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [show (1101 : ℝ) = ((1101 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (A : ℝ)*2^1101),
      mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (2 : ℝ)^(A : ℝ))]
  have hd := mul_le_mul he hv (by positivity) (by positivity)
  rw [mul_assoc ((L n)^20),← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hd
  have hi := mul_le_mul_of_nonneg_left (show (A : ℝ)-1101 +
      (75/100*(A : ℝ)-1101)*((l : ℝ)-1) ≤ (l : ℝ)*((A : ℝ)-l-1100) by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hl'₀)])
    (show 0 ≤ (1 : ℝ) by norm_num)
  rw [one_mul,one_mul] at hi
  have h₁ : (A.choose l : ℝ)*(n.choose l : ℝ) ≤ ((A : ℝ)*n)^l := by
    rw [mul_pow]
    exact_mod_cast Nat.mul_le_mul (Nat.choose_le_pow A l) (Nat.choose_le_pow n l)
  have h₂ : ((A : ℝ)*n)^l = (A : ℝ)*n * ((A : ℝ)*n)^(l-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hl]
  rw [h₂] at h₁
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) hn').mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hi) (by positivity))
  linarith only [hd,mul_le_mul_of_nonneg_right h₁ hn'.le]
theorem L41_aux39 (hr : regular n A H) (U : Block n) :
    ((pairs U ∩ inside H).card : ℝ) = ∑ V ∈ H, d (U ∩ V).card := by
  have hh : pairs U ∩ inside H = H.biUnion (fun V => pairs (U ∩ V)) := by
    ext e
    simp only [pairs,inside,Finset.mem_inter,Finset.mem_biUnion,Finset.mem_powersetCard]
    have hi (V : Block n) : e ⊆ U ∩ V ↔ e ⊆ U ∧ e ⊆ V :=
      ⟨fun h => ⟨h.trans Finset.inter_subset_left,h.trans Finset.inter_subset_right⟩,
        fun h _ ha => Finset.mem_inter.mpr ⟨h.1 ha,h.2 ha⟩⟩
    simp only [hi]
    grind
  have hd : (H : Set (Block n)).PairwiseDisjoint (fun V => pairs (U ∩ V)) := by
    intro V hv W hw hn
    exact (L41_aux7 (hr.2.2 V hv W hw hn)).mono
      (Finset.powersetCard_mono Finset.inter_subset_right)
      (Finset.powersetCard_mono Finset.inter_subset_right)
  rw [hh, Finset.card_biUnion hd,Nat.cast_sum]
  simp only [pairs,Finset.card_powersetCard,d]
theorem L41_aux40 (hr : regular n A H) (U : Block n) :
    (∑ V ∈ H, ((U ∩ V).card : ℝ)) ≤ 1100 * U.card := by
  have he (V : Block n) : ((U ∩ V).card : ℝ) =
      ∑ a ∈ U, if a ∈ V then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter]
  simp only [he]
  rw [Finset.sum_comm,mul_comm,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.sum_boole]
  by_cases h : ∃ W ∈ H, a ∈ W
  · obtain ⟨W,hw,ha⟩ := h
    have hs : (H.filter fun V => a ∈ V) ⊆ component H W := by
      intro V hv
      obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hv,Relation.ReflTransGen.single
        ⟨hw,hv,Finset.not_disjoint_iff.mpr ⟨a,ha,hv'⟩⟩⟩
    exact_mod_cast (Finset.card_le_card hs).trans (hr.2.1 W hw).2
  have hz : (H.filter fun V => a ∈ V) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun V hv => h ⟨V,Finset.mem_filter.mp hv⟩
  rw [hz]; norm_num
theorem L41_aux41 (hr : regular n A H) (U V : Block n) (hv : V ∈ H)
    (hu : U.card = A) :
    let l := (U \ V).card
    (l : ℝ)*((A : ℝ)-l-1100) ≤ ((pairs U \ inside H).card : ℝ) := by
  let W := U \ V
  let l := W.card
  let t := (U ∩ V).card
  have hi (Z : Block n) (hz : Z ∈ H.erase V) :
      d (U ∩ Z).card ≤ d (W ∩ Z).card + (W ∩ Z).card := by
    obtain ⟨hne,hz⟩ := Finset.mem_erase.mp hz
    have hc : (U ∩ Z).card ≤ (W ∩ Z).card + 1 := by
      have hs : U ∩ Z ⊆ W ∩ Z ∪ V ∩ Z := by
        intro a ha
        obtain ⟨hu,hz⟩ := Finset.mem_inter.mp ha
        by_cases h : a ∈ V
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨h,hz⟩))
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hu,h⟩,hz⟩))
      exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (hr.2.2 V hv Z hz hne.symm) _))
    have hq : d (U ∩ Z).card ≤ d ((W ∩ Z).card+1) :=
      Nat.cast_le.mpr (Nat.choose_le_choose _ hc)
    refine hq.trans (le_of_eq ?_)
    rw [d,d,Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_succ]
    ring
  have ht : (l : ℝ) + t = A := by
    exact_mod_cast (Finset.card_sdiff_add_card_inter U V).trans hu
  have hh := Finset.sum_le_sum hi
  have hw : (∑ Z ∈ H, d (W ∩ Z).card) ≤ d l := by
    rw [← L41_aux39 hr]
    have hw' : (pairs W ∩ inside H).card ≤ (pairs W).card := Finset.card_le_card Finset.inter_subset_left
    rw [pairs,Finset.card_powersetCard] at hw'
    exact Nat.cast_le.mpr hw'
  have hx := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset V H)
    (f := fun Z => d (W ∩ Z).card + (W ∩ Z).card) (by intros; unfold d; positivity)
  simp only [Finset.sum_add_distrib] at hx hh
  have he := L41_aux39 hr U
  rw [← Finset.sum_erase_add _ _ hv] at he
  have he' : ((pairs U \ inside H).card : ℝ) + ((pairs U ∩ inside H).card : ℝ) = d A := by
    rw [← Nat.cast_add,Finset.card_sdiff_add_card_inter,pairs,Finset.card_powersetCard,hu,d]
  have hi' : d A = d t + d l + (t : ℝ)*l := by
    simp only [d,Nat.cast_choose_two]
    rw [← ht]
    ring
  have hi'' := L41_aux40 hr W
  change (l : ℝ)*((A : ℝ)-l-1100) ≤ _
  rw [← ht]
  linarith! only [hi',hi'',he',he,hh,hx,hw]
theorem L41_aux42 (_hr : regular n A H) {V : Block n} (_hv : V ∈ H)
    (Z : Block n) (hz : Z ∈ H) :
    Z ⊆ unionV (component H V) ∨ Disjoint Z (unionV (component H V)) := by
  by_cases ha : Disjoint Z (unionV (component H V))
  · exact Or.inr ha
  obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp ha
  obtain ⟨W,hw,hc⟩ := Finset.mem_biUnion.mp hb
  obtain ⟨hw,ht⟩ := Finset.mem_filter.mp hw
  have hs : Z ∈ component H V := Finset.mem_filter.mpr
    ⟨hz,ht.tail ⟨hw,hz,Finset.not_disjoint_iff.mpr ⟨a,hc,ha⟩⟩⟩
  exact Or.inl fun b hb => Finset.mem_biUnion.mpr ⟨Z,hs,hb⟩
theorem L41_aux43 (hr : regular n A H) (U : Block n)
    (D : Fam n) (hd : D ⊆ H) :
    (∑ V ∈ D, (U ∩ V).card) ≤ (U ∩ unionV D).card + D.card^2 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert V D hv ih =>
    have hD : D ⊆ H := (Finset.subset_insert _ _).trans hd
    have hV := hd (Finset.mem_insert_self _ _)
    have h₁ : ((U ∩ V) ∩ (U ∩ unionV D)).card ≤ D.card := by
      have hs : ((U ∩ V) ∩ (U ∩ unionV D)) ⊆ D.biUnion (fun W => V ∩ W) := by
        intro a ha
        obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp ha
        obtain ⟨W,hw,haW⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h₂).2
        exact Finset.mem_biUnion.mpr ⟨W,hw,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h₁).2,haW⟩⟩
      refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
      calc
        _ ≤ ∑ _W ∈ D, (1 : ℕ) := Finset.sum_le_sum fun W hw =>
          hr.2.2 V hV W (hD hw) (fun he => hv (he.symm ▸ hw))
        _ = _ := by simp
    have h₂ := Finset.card_union_add_card_inter (U ∩ V) (U ∩ unionV D)
    have h₃ : U ∩ V ∪ U ∩ unionV D = U ∩ unionV (insert V D) := by
      rw [unionV,unionV,Finset.biUnion_insert,Finset.inter_union_distrib_left]
      rfl
    rw [h₃] at h₂
    rw [Finset.sum_insert hv, Finset.card_insert_of_notMem hv]
    nlinarith only [ih hD,h₁,h₂,Nat.zero_le D.card]
set_option maxHeartbeats 800000 in
theorem L41_aux44 (hn : cutoff ≤ n) (h : Sparse n A x) (hr : regular n A H)
    {V : Block n} (hv : V ∈ H) (W : Block n) (hw : W ⊆ unionV (component H V))
    (ht : 2 ≤ W.card) (hc : ∀ Z ∈ H, 4*(W ∩ Z).card ≤ 3*A) :
    ((pairs W ∩ inside H).card : ℝ) ≤ 1 + 45/100*(A : ℝ)*((W.card : ℝ)-2) := by
  have ha := (L41_aux35 hn h).2.1
  have ht' : (2 : ℝ) ≤ W.card := by exact_mod_cast ht
  by_cases hs : (W.card : ℝ) ≤ 8/10 * A
  · have hu : ((pairs W ∩ inside H).card : ℝ) ≤ d W.card := by
      have hh : (pairs W ∩ inside H).card ≤ (pairs W).card :=
        Finset.card_le_card Finset.inter_subset_left
      rw [pairs, Finset.card_powersetCard] at hh
      exact Nat.cast_le.mpr hh
    rw [d,Nat.cast_choose_two] at hu
    nlinarith only [hu,mul_nonneg (show 0 ≤ 9/10*(A : ℝ)-W.card-1 by linarith only [hs,ha])
      (sub_nonneg.mpr ht')]
  let C := component H V
  have hsub : C ⊆ H := Finset.filter_subset _ _
  have hu (Z) (hz : Z ∈ H) (hz' : Z ∉ C) : W ∩ Z = ∅ := by
    have he : Disjoint Z (unionV C) := by
      by_contra! hd
      obtain ⟨a,hz₁,hz₂⟩ := Finset.not_disjoint_iff.mp hd
      obtain ⟨Y,hy,ha⟩ := Finset.mem_biUnion.mp hz₂
      obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
      exact hz' (Finset.mem_filter.mpr ⟨hz,he.tail
        ⟨hy,hz,Finset.not_disjoint_iff.mpr ⟨a,ha,hz₁⟩⟩⟩)
    exact Finset.disjoint_iff_inter_eq_empty.mp (he.symm.mono_left hw)
  rw [L41_aux39 hr]
  have he : (∑ Z ∈ C, d (W ∩ Z).card) = ∑ Z ∈ H, d (W ∩ Z).card := by
    apply Finset.sum_subset hsub
    intro Z hz hz'
    simp [hu Z hz hz',d]
  rw [← he]
  have hi (Z) (hz : Z ∈ C) : d (W ∩ Z).card ≤
      (3/8*(A : ℝ))*((W ∩ Z).card : ℝ) := by
    have hz' : 4*((W ∩ Z).card : ℝ) ≤ 3*A := by exact_mod_cast hc Z (hsub hz)
    rw [d,Nat.cast_choose_two]
    nlinarith only [hz',show (0 : ℝ) ≤ (W ∩ Z).card by positivity]
  have hh := Finset.sum_le_sum hi
  rw [← Finset.mul_sum] at hh
  have hg := L41_aux43 hr W C hsub
  have h₁ : C.card ≤ 1100 := (hr.2.1 V hv).2
  have h₂ : ((∑ Z ∈ C, (W ∩ Z).card) : ℝ) ≤ (W.card : ℝ) + 1100^2 := by
    exact_mod_cast hg.trans (Nat.add_le_add
      (Finset.card_le_card Finset.inter_subset_left) (Nat.pow_le_pow_left h₁ 2))
  linarith only [hh,mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ (A : ℝ) by positivity),mul_le_mul_of_nonneg_left
      (show 7000000 ≤ (W.card : ℝ) by linarith only [ha,hs])
      (show 0 ≤ (A : ℝ) by positivity),ha]
theorem L41_aux45 (hr : regular n A H) (U : Block n) {V : Block n} (hv : V ∈ H) :
    let D := unionV (component H V)
    ((pairs U ∩ inside H).card : ℝ) =
      ((pairs (U ∩ D) ∩ inside H).card : ℝ) + ((pairs (U \ D) ∩ inside H).card : ℝ) := by
  let D := unionV (component H V)
  dsimp only
  rw [L41_aux39 hr,L41_aux39 hr,L41_aux39 hr,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro Z hz
  rcases L41_aux42 hr hv Z hz with h|h
  · have h₁ : U ∩ D ∩ Z = U ∩ Z := by
      ext a
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ha => ⟨⟨ha.1,h ha.2⟩,ha.2⟩⟩
    have h₂ : (U \ D) ∩ Z = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.sdiff_disjoint.mono_right h)
    rw [h₁,h₂]
    simp [d]
  have h₁ : U ∩ D ∩ Z = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (h.symm.mono_left Finset.inter_subset_right)
  have h₂ : (U \ D) ∩ Z = U ∩ Z := by
    ext a
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ha => ⟨⟨ha.1,Finset.disjoint_left.mp h ha.2⟩,ha.2⟩⟩
  rw [h₁,h₂]
  simp [d]
set_option maxHeartbeats 1200000 in
theorem L41_aux46 (hn : cutoff ≤ n) (h : Sparse n A x) (hr : regular n A H)
    {l : ℕ} (hl : l ≤ A) (S : Fam n)
    (hs : ∀ U ∈ S, U.card = l ∧ (∀ Z ∈ H, 4*(U ∩ Z).card ≤ 3*A) ∧
      ∃ Z ∈ H, 2 ≤ (U ∩ Z).card)
    (ih : ∀ m < l, (∑ U ∈ (Finset.univ : Block n).powersetCard m with
        (∀ Z ∈ H, 4*(U ∩ Z).card ≤ 3*A), (2 : ℝ)^(((pairs U ∩ inside H).card : ℝ))) ≤
      2*(n.choose m : ℝ)) :
    (∑ U ∈ S, (2 : ℝ)^(((pairs U ∩ inside H).card : ℝ))) ≤
      (H.card : ℝ) * (((l+1 : ℕ) : ℝ) * ((n.choose l : ℝ)*((L n)^6/(n : ℝ)^2))) := by
  let f := fun U : Block n => (2 : ℝ)^(((pairs U ∩ inside H).card : ℝ))
  let good := fun U : Block n => ∀ Z ∈ H, 4*(U ∩ Z).card ≤ 3*A
  let D := fun V => unionV (component H V)
  apply L41_aux34 S H f (fun V U => 2 ≤ (U ∩ V).card)
    _ (by intros; unfold f; positivity) (fun U hu => (hs U hu).2.2)
  intro V hv
  have hd : (D V).card ≤ 1100*A :=
    (L40_aux14 hr (show component H V ⊆ H from Finset.filter_subset _ _)).trans
      (Nat.mul_le_mul_right A (hr.2.1 V hv).2)
  have hV : V ⊆ D V := fun a ha => Finset.mem_biUnion.mpr
    ⟨V,Finset.mem_filter.mpr ⟨hv,Relation.ReflTransGen.refl⟩,ha⟩
  let Y := S.filter fun U => 2 ≤ (U ∩ V).card
  have hy (U) (hu : U ∈ Y) : ∃ t ∈ Finset.range (l+1), (U ∩ D V).card = t := by
    have hh : (U ∩ D V).card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
    rw [(hs U (Finset.mem_filter.mp hu).1).1] at hh
    exact ⟨_,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hh),rfl⟩
  rw [← Finset.card_range (l+1)]
  apply L41_aux34 Y (Finset.range (l+1)) f (fun t U => (U ∩ D V).card = t)
    _ (by intros; unfold f; positivity) hy
  intro t ht
  let B := Y.filter fun U => (U ∩ D V).card = t
  by_cases he : B.Nonempty
  · have ht₂ : 2 ≤ t := by
      obtain ⟨U,hu⟩ := he
      obtain ⟨hu,ht'⟩ := Finset.mem_filter.mp hu
      rw [← ht']
      have hsub : U ∩ V ⊆ U ∩ D V := fun _ h => Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp h).1,hV (Finset.mem_inter.mp h).2⟩
      exact (Finset.mem_filter.mp hu).2.trans (Finset.card_le_card hsub)
    have ht' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    let M := ((Finset.univ : Block n).powersetCard (l-t)).filter good
    let z := (2 : ℝ)^(1 + 45/100*(A : ℝ)*((t : ℝ)-2))
    have hz : 0 ≤ z := by unfold z; positivity
    have hsum : (∑ U ∈ B, f U) ≤ ∑ a ∈ ((D V).powersetCard t) ×ˢ M, f a.2 * z := by
      apply L41_aux33 B _ f _ (fun a => a.1 ∪ a.2) (by intros; unfold f; positivity)
      intro U hu
      obtain ⟨hu,hu'⟩ := Finset.mem_filter.mp hu
      obtain ⟨hU,hg,_⟩ := hs U (Finset.mem_filter.mp hu).1
      have hq (W : Block n) (hw : W ⊆ U) : good W := by
        intro Z hZ
        have hi : W ∩ Z ⊆ U ∩ Z := fun _ h => Finset.mem_inter.mpr
          ⟨hw (Finset.mem_inter.mp h).1,(Finset.mem_inter.mp h).2⟩
        exact (Nat.mul_le_mul_left _ (Finset.card_le_card hi)).trans (hg _ hZ)
      have hc := Finset.card_sdiff_add_card_inter U (D V)
      refine ⟨(U ∩ D V, U \ D V),Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,hu'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _,show (U \ D V).card = l-t by omega⟩,
            hq _ Finset.sdiff_subset⟩⟩,?_,?_⟩
      · exact (Finset.union_comm _ _).trans (Finset.sdiff_union_inter _ _)
      have hh := L41_aux44 hn h hr hv (U ∩ D V) Finset.inter_subset_right
        (by omega) (hq _ Finset.inter_subset_left)
      rw [hu'] at hh
      change f U ≤ f (U \ D V) * z
      unfold f z
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),L41_aux45 hr U hv]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith! only [hh]
    have hi : (∑ U ∈ M, f U) ≤ 2 * (n.choose (l-t) : ℝ) := ih _ (by omega)
    rw [Finset.sum_product] at hsum
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,← Finset.sum_mul] at hsum
    refine hsum.trans (le_trans ?_ (L41_aux37 hn h hl ht' ht₂ _ hd))
    rw [mul_assoc ((↑((D V).card.choose t) : ℝ)) (2 * (n.choose (l-t) : ℝ)) z]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi hz) (by positivity)
  change (∑ U ∈ B, f U) ≤ _
  rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
  positivity
theorem L41_aux47 (hn : cutoff ≤ n) (h : Sparse n A x)
    (hr : regular n A H) :
    (A : ℝ)+1 ≤ (L n)^2 ∧ (H.card : ℝ) ≤ n ∧
      ((A : ℝ)+1) * ((L n)^6/(n : ℝ)^2) ≤ 1/n ∧
      (H.card : ℝ)*((L n)^23/n) ≤ eps n/1000 ∧
      nu n A*((L n)^23/n) ≤ eps n/1000 ∧ (L n)^23/n < 1 := by
  have hn0 : (0 : ℝ) < n := by linarith only [(L36_aux1 hn).1]
  have hl := (L36_aux2 hn).1
  have hl' : 1 ≤ L n := by linarith only [hl]
  have hL : 0 < L n := by linarith only [hl]
  have hh := (L38_aux2 hn h).2.1
  obtain ⟨hm,hu,_,hv,_,he,he',he''⟩ := L40_aux21 hn h
  have hm' : 0 ≤ nu n A := by linarith only [hm]
  have ha : (A : ℝ)+1 ≤ (L n)^2 := by nlinarith only [hl,hh]
  have hb : 2000*(L n)^25 ≤ (L n)^40 := by
    linarith only [mul_le_mul_of_nonneg_right hl (pow_pos hL 25).le,
      pow_le_pow_right₀ hl' (by decide : 26 ≤ 40),pow_pos hL 25]
  have hc : 2000*(L n)^25*nu n A ≤ n := (mul_le_mul_of_nonneg_right hb hm').trans hu
  have hd : 2*nu n A*((L n)^23/n) ≤ eps n/1000 := by
    rw [← mul_div_assoc, div_le_iff₀ hn0]
    apply le_of_mul_le_mul_right _ (pow_pos hL 2)
    linarith only [hc,mul_le_mul_of_nonneg_right he hn0.le]
  have ht := one_le_pow₀ (n := 25) hl'
  have hx := mul_le_mul_of_nonneg_right ht hm'
  have hq : 0 ≤ (L n)^23/n := by positivity
  refine ⟨ha, by linarith only [hr.1,hc,hx,hm],?_,
    (mul_le_mul_of_nonneg_right hr.1 hq).trans hd,
    (mul_le_mul_of_nonneg_right (by linarith only [hm] : nu n A ≤ 2*nu n A) hq).trans hd,?_⟩
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hn0]
    have h₁ : (L n)^8 ≤ n := (pow_le_pow_right₀ hl' (by decide : 8 ≤ 40)).trans hv
    have h₂ := mul_le_mul_of_nonneg_right ha (pow_pos hL 6).le
    apply le_trans _ (show (n : ℝ)*n ≤ 1*(n : ℝ)^2 by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith only [h₁,h₂]) hn0.le
  linarith only [hd,he'',mul_le_mul_of_nonneg_right hm hq,hq]
set_option maxHeartbeats 900000 in
theorem L41_aux48 (hn : cutoff ≤ n) (h : Sparse n A x) (hr : regular n A H)
    (l : ℕ) (hl : l ≤ A) :
    (∑ U ∈ (Finset.univ : Block n).powersetCard l with
      (∀ Z ∈ H, 4*(U ∩ Z).card ≤ 3*A), (2 : ℝ)^(((pairs U ∩ inside H).card : ℝ))) ≤
      2*(n.choose l : ℝ) := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    let C := ((Finset.univ : Block n).powersetCard l).filter fun U =>
      ∀ Z ∈ H, 4*(U ∩ Z).card ≤ 3*A
    let B := fun U : Block n => ∃ Z ∈ H, 2 ≤ (U ∩ Z).card
    let w := fun U : Block n => (2 : ℝ)^(((pairs U ∩ inside H).card : ℝ))
    have he : (∑ U ∈ C with B U, w U) ≤ (n.choose l : ℝ) := by
      have hs (U) (hu : U ∈ C.filter B) :
          U.card = l ∧ (∀ Z ∈ H, 4*(U ∩ Z).card ≤ 3*A) ∧ ∃ Z ∈ H, 2 ≤ (U ∩ Z).card := by
        obtain ⟨hh,hb⟩ := Finset.mem_filter.mp hu
        obtain ⟨ha,hc⟩ := Finset.mem_filter.mp hh
        exact ⟨(Finset.mem_powersetCard.mp ha).2,hc,hb⟩
      apply (L41_aux46 hn h hr hl _ hs (fun m hm => ih m hm (by omega))).trans
      obtain ⟨_,hH,ha,_,_,_⟩ := L41_aux47 hn h hr
      have hn' : (0 : ℝ) < n := by linarith only [(L36_aux1 hn).1]
      have ht : ((l+1 : ℕ) : ℝ) ≤ (A : ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hl 1
      have hh := (mul_le_mul_of_nonneg_right ht
        (by positivity : 0 ≤ (L n)^6/(n : ℝ)^2)).trans ha
      have hi := mul_le_mul hH hh (by positivity) hn'.le
      rw [mul_div_cancel₀ _ hn'.ne'] at hi
      linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (n.choose l))]
    have hf : (∑ U ∈ C with ¬ B U, w U) ≤ (n.choose l : ℝ) := by
      have hh (U) (hu : U ∈ C.filter (fun U => ¬ B U)) : w U = 1 := by
        have hd : Disjoint (pairs U) (inside H) := by
          rw [inside,Finset.disjoint_biUnion_right]
          intro V hv
          exact L41_aux7 (by
            by_contra! h'
            exact (Finset.mem_filter.mp hu).2 ⟨V,hv,h'⟩)
        simp [w,Finset.disjoint_iff_inter_eq_empty.mp hd]
      rw [Finset.sum_congr rfl hh,Finset.sum_const,nsmul_eq_mul,mul_one]
      apply Nat.cast_le.mpr
      have hc : C.card ≤ n.choose l := by
        simpa [Finset.card_powersetCard] using
          (show C.card ≤ ((Finset.univ : Block n).powersetCard l).card from Finset.card_filter_le _ _)
      exact (Finset.card_filter_le _ _).trans hc
    change (∑ U ∈ C, w U) ≤ _
    rw [← Finset.sum_filter_add_sum_filter_not C B w]
    linarith only [he,hf]
set_option maxHeartbeats 900000 in
theorem L41_aux49 (hn : cutoff ≤ n) (h : Sparse n A x) (hr : regular n A H)
    (S : Fam n) (hs : ∀ U ∈ S, U.card = A ∧ U ∉ H ∧ ∃ Z ∈ H, 3*A < 4*(U ∩ Z).card) :
    (∑ U ∈ S, (2 : ℝ)^(-((pairs U \ inside H).card : ℝ))) ≤
      (H.card : ℝ) * (((A+1 : ℕ) : ℝ) * ((L n)^20/n)) := by
  let w := fun U : Block n => (2 : ℝ)^(-((pairs U \ inside H).card : ℝ))
  apply L41_aux34 S H w (fun V U => 3*A < 4*(U ∩ V).card)
    _ (by intros; unfold w; positivity) (fun U hu => (hs U hu).2.2)
  intro V hv
  let Y := S.filter fun U => 3*A < 4*(U ∩ V).card
  have hv' := (hr.2.1 V hv).1
  have hy (U) (hu : U ∈ Y) : ∃ l ∈ Finset.range (A+1), (U \ V).card = l := by
    have hh : (U \ V).card ≤ U.card := Finset.card_le_card Finset.sdiff_subset
    rw [(hs U (Finset.mem_filter.mp hu).1).1] at hh
    exact ⟨_,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hh),rfl⟩
  rw [← Finset.card_range (A+1)]
  apply L41_aux34 Y (Finset.range (A+1)) w (fun l U => (U \ V).card = l)
    _ (by intros; unfold w; positivity) hy
  intro l _
  let T := Y.filter fun U => (U \ V).card = l
  have hh (U) (hu : U ∈ T) : U.card = A ∧ (U \ V).card = l ∧
      (V \ U).card = l ∧ 1 ≤ l ∧ 4*l ≤ A := by
    obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu,hi⟩ := Finset.mem_filter.mp hu
    obtain ⟨ha,hb,_⟩ := hs U hu
    have h₁ := Finset.card_sdiff_add_card_inter U V
    have h₂ := Finset.card_sdiff_add_card_inter V U
    rw [Finset.inter_comm V U] at h₂
    have hne : 0 < (U \ V).card := by
      by_contra! hz
      have hs := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp (by omega : (U \ V).card = 0))
      exact hb ((Finset.eq_of_subset_of_card_le hs (by omega)) ▸ hv)
    exact ⟨ha,hl,by omega,by omega,by omega⟩
  by_cases ht : T.Nonempty
  · let z := (2 : ℝ)^(-((l : ℝ)*((A : ℝ)-l-1100)))
    let C := (V.powersetCard l) ×ˢ ((Finset.univ : Block n).powersetCard l)
    have hc : (∑ U ∈ T, w U) ≤ ∑ _a ∈ C, z := by
      apply L41_aux33 T C w (fun _ => z) (fun a => (V \ a.1) ∪ a.2)
        (by intros; unfold z; positivity)
      intro U hU
      obtain ⟨ha,hl,hv',_⟩ := hh U hU
      refine ⟨(V \ U,U \ V),Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,hv'⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hl⟩⟩,?_,?_⟩
      · ext a
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      have he := L41_aux41 hr U V hv ha
      dsimp only at he
      rw [hl] at he
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg he)
    obtain ⟨U,hU⟩ := ht
    obtain ⟨_,_,_,hl,hl'⟩ := hh U hU
    rw [Finset.sum_const, nsmul_eq_mul, show C.card = A.choose l * n.choose l by
      simp [C,hv'],Nat.cast_mul] at hc
    exact hc.trans (L41_aux38 hn h hl hl')
  change (∑ U ∈ T, w U) ≤ _
  rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.sum_empty]
  positivity
set_option maxHeartbeats 1200000 in
theorem L41_aux50 (hn : cutoff ≤ n) (h : Sparse n A x) (hr : regular n A H)
    (S : Fam n) (hs : ∀ U ∈ S, U.card = A ∧ U ∉ H ∧ ¬ Disjoint (pairs U) (inside H)) :
    (∑ U ∈ S, (2 : ℝ)^(-((pairs U \ inside H).card : ℝ))) ≤
      (H.card : ℝ) * ((L n)^23/n) := by
  let p := fun U : Block n => ∀ Z ∈ H, 4*(U ∩ Z).card ≤ 3*A
  let T := S.filter p
  let f := fun U : Block n => (2 : ℝ)^(((pairs U ∩ inside H).card : ℝ))
  let w := fun U : Block n => (2 : ℝ)^(-((pairs U \ inside H).card : ℝ))
  have ht (U) (hu : U ∈ T) : U.card = A ∧ (∀ Z ∈ H, 4*(U ∩ Z).card ≤ 3*A) ∧
      ∃ Z ∈ H, 2 ≤ (U ∩ Z).card := by
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hu
    obtain ⟨hc,_,hd⟩ := hs U hu
    refine ⟨hc,hp,?_⟩
    by_contra! he
    apply hd
    rw [inside, Finset.disjoint_biUnion_right]
    exact fun Z hz => L41_aux7 (by have := he Z hz; omega)
  have hw (U) (hu : U ∈ T) : w U = f U * (2 : ℝ)^(-d A) := by
    have hh : ((pairs U \ inside H).card : ℝ) + ((pairs U ∩ inside H).card : ℝ) = d A := by
      rw [← Nat.cast_add,Finset.card_sdiff_add_card_inter,pairs,Finset.card_powersetCard,
        (ht U hu).1,d]
    unfold w f
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    linarith only [hh]
  have h₁ := L41_aux46 hn h hr (le_refl A) T ht
    (fun m hm => L41_aux48 hn h hr m hm.le)
  have h₂ : (∑ U ∈ T, w U) ≤ (H.card : ℝ)*(((A+1 : ℕ) : ℝ)*((L n)^6/n)) := by
    rw [Finset.sum_congr rfl hw, ← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    have hm : nu n A ≤ n := by
      have hv := L40_aux21 hn h
      have hl := (L36_aux2 hn).1
      have hh := one_le_pow₀ (n := 40) (show 1 ≤ L n by linarith only [hl])
      linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ nu n A by linarith only [hv.1]),hv.2.1]
    have hn' : (0 : ℝ) < n := by linarith only [(L36_aux1 hn).1]
    have he : (n : ℝ) * ((L n)^6/(n : ℝ)^2) = (L n)^6 / n := by field_simp
    have hh := mul_le_mul_of_nonneg_right hm (show 0 ≤
      (H.card : ℝ) * ((A+1 : ℕ) : ℝ) * ((L n)^6/(n : ℝ)^2) by positivity)
    unfold nu at hh
    have hi := congrArg (fun a : ℝ => (H.card : ℝ)*((A+1 : ℕ) : ℝ)*a) he
    linarith only [hi,hh]
  have h₃ := L41_aux49 hn h hr (S.filter fun U => ¬ p U) (by
    intro U hu
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hu
    refine ⟨(hs U hu).1,(hs U hu).2.1,?_⟩
    unfold p at hp
    push Not at hp
    exact hp)
  change (∑ U ∈ S, w U) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S p w]
  refine (add_le_add h₂ h₃).trans ?_
  rw [← mul_add,← mul_add,← add_div,← mul_div_assoc,Nat.cast_succ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hl := (L36_aux2 hn).1
  have hL : 0 < L n := by linarith only [hl]
  have ha := (L41_aux47 hn h hr).1
  have he := pow_le_pow_right₀ (show 1 ≤ L n by linarith only [hl]) (by decide : 6 ≤ 20)
  linarith only [mul_le_mul ha (add_le_add he (le_refl ((L n)^20))) (by positivity)
    (by positivity),mul_le_mul_of_nonneg_right hl (pow_pos hL 22).le,pow_pos hL 22]
theorem L41_aux51 (hn : cutoff ≤ n) (h : Sparse n A x) {U : Block n} (hu : U.card = A) :
    regular n A {U} := by
  have hm := (L40_aux21 hn h).1
  refine ⟨by rw [Finset.card_singleton,Nat.cast_one]; linarith only [hm],?_,?_⟩
  · intro V hv
    have hs : (component {U} V).card ≤ ({U} : Fam n).card := Finset.card_filter_le _ _
    rw [Finset.card_singleton] at hs
    rw [Finset.mem_singleton.mp hv]
    exact ⟨hu,by have := Finset.mem_singleton.mp hv; subst V; omega⟩
  intro V hv W hw he
  exact False.elim (he ((Finset.mem_singleton.mp hv).trans (Finset.mem_singleton.mp hw).symm))
theorem L41_aux52 (hn : cutoff ≤ n) (h : Sparse n A x) :
    (2 : ℝ)^(-d A) ≤ (L n)^23/n := by
  have hl := (L36_aux2 hn).1
  have hn0 : (0 : ℝ) < n := by linarith only [(L36_aux1 hn).1]
  have ha := (L38_aux2 hn h).1
  have hh : L n ≤ d A := by
    rw [d, Nat.cast_choose_two]
    nlinarith only [ha,hl]
  have he : (n : ℝ) ≤ (2 : ℝ)^(d A) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),← Real.log_le_iff_le_exp hn0]
    linarith only [mul_le_mul_of_nonneg_right hh
      (show 0 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]),(L38_aux2 hn h).2.2.1]
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),inv_eq_one_div]
  exact (one_div_le_one_div_of_le hn0 he).trans
    (div_le_div_of_nonneg_right (one_le_pow₀ (by linarith only [hl])) hn0.le)
theorem L41_aux53 (hn : cutoff ≤ n) (h : Sparse n A x)
    {U : Block n} (hu : U.card = A) (S : Fam n) (hs : ∀ V ∈ S, V.card = A) :
    (∑ V ∈ S with V ≠ U ∧ ¬ Disjoint (pairs U) (pairs V),
      (2 : ℝ)^(-((pairs V \ pairs U).card : ℝ))) ≤ (L n)^23/n ∧
    (∑ V ∈ S with ¬ Disjoint (pairs U) (pairs V), (2 : ℝ)^(-d A)) ≤
      2*((L n)^23/n) := by
  let T := S.filter fun V => V ≠ U ∧ ¬ Disjoint (pairs U) (pairs V)
  have he : inside {U} = pairs U := by simp [inside]
  have hb := L41_aux50 hn h (L41_aux51 hn h hu) T (by
    intro V hv
    obtain ⟨hv,hv',hd⟩ := Finset.mem_filter.mp hv
    exact ⟨hs _ hv,fun h => hv' (Finset.mem_singleton.mp h),by rw [he]; exact fun h => hd h.symm⟩)
  rw [Finset.card_singleton,Nat.cast_one,one_mul] at hb
  simp only [he] at hb
  refine ⟨hb,?_⟩
  have hh : (∑ _V ∈ T, (2 : ℝ)^(-d A)) ≤ (L n)^23/n := by
    refine le_trans ?_ hb
    apply Finset.sum_le_sum
    intro V hv
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply neg_le_neg
    have hc : (pairs V \ pairs U).card ≤ (pairs V).card := Finset.card_le_card Finset.sdiff_subset
    have hv' : (pairs V).card = A.choose 2 := by
      rw [pairs,Finset.card_powersetCard,hs V (Finset.mem_filter.mp hv).1]
    rw [hv'] at hc
    exact Nat.cast_le.mpr hc
  let Y := S.filter fun V => ¬ Disjoint (pairs U) (pairs V)
  have hy : Y ⊆ insert U T := by
    intro V hv
    by_cases h : V = U
    · exact Finset.mem_insert.mpr (Or.inl h)
    obtain ⟨hv,hd⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hv,h,hd⟩))
  have hc : (Y.card : ℝ) ≤ (T.card : ℝ)+1 := by
    exact_mod_cast (Finset.card_le_card hy).trans (Finset.card_insert_le _ _)
  rw [Finset.sum_const,nsmul_eq_mul] at hh ⊢
  change (Y.card : ℝ)*_ ≤ _
  linarith only [hh,L41_aux52 hn h,mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (2 : ℝ)^(-d A) by positivity)]
theorem L41_aux54 (hn : cutoff ≤ n) (h : Sparse n A x) (hr : regular n A H) :
    let T := (Finset.univ : Block n).powersetCard A
    let W := T.filter fun U => Disjoint (pairs U) (inside H)
    let a := ∑ _U ∈ W, (2 : ℝ)^(-d A)
    a ≤ nu n A ∧ nu n A - 2*(eps n/1000) ≤ a := by
  let T := (Finset.univ : Block n).powersetCard A
  let W := T.filter fun U => Disjoint (pairs U) (inside H)
  let S := T.filter fun U => ¬ Disjoint (pairs U) (inside H)
  let w := fun _ : Block n => (2 : ℝ)^(-d A)
  have hu : (∑ U ∈ T, w U) = nu n A := by
    simp [T,w,nu]
  have ha : (∑ U ∈ W, w U) + ∑ U ∈ S, w U = nu n A :=
    (Finset.sum_filter_add_sum_filter_not T _ w).trans hu
  have hb : (∑ U ∈ S, w U) ≤ (H.card : ℝ)*(2*((L n)^23/n)) := by
    apply L41_aux34 S H w (fun V U => ¬ Disjoint (pairs V) (pairs U))
      _ (by intros; unfold w; positivity)
    · intro U hu
      have hd := (Finset.mem_filter.mp hu).2
      rw [inside,Finset.disjoint_biUnion_right] at hd
      push Not at hd
      obtain ⟨V,hv,hv'⟩ := hd
      exact ⟨V,hv,fun h => hv' h.symm⟩
    intro V hv
    exact (L41_aux53 hn h (hr.2.1 V hv).1 S (fun U hU =>
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2)).2
  change (∑ U ∈ W, w U) ≤ nu n A ∧ nu n A-2*(eps n/1000) ≤ ∑ U ∈ W, w U
  have hh : 0 ≤ ∑ U ∈ S, w U := Finset.sum_nonneg (fun _ _ => by unfold w; positivity)
  constructor <;> linarith only [ha,hb,hh,(L41_aux47 hn h hr).2.2.2.1]
set_option maxHeartbeats 1000000 in
theorem L41_aux55 (hn : cutoff ≤ n) (h : Sparse n A x)
    (hr : regular n A H) :
    let D := pairs (Finset.univ : Block n) \ inside H
    let T := ((Finset.univ : Block n).powersetCard A).filter fun U =>
      Disjoint (pairs U) (inside H)
    let C := D.powerset.filter fun R => ∀ U ∈ T, ¬ pairs U ⊆ R
    0 < (C.card : ℝ)/(2 : ℝ)^D.card ∧
      Real.log ((C.card : ℝ)/(2 : ℝ)^D.card) ≤ -nu n A + eps n/100 := by
  let D := pairs (Finset.univ : Block n) \ inside H
  let T := ((Finset.univ : Block n).powersetCard A).filter fun U =>
    Disjoint (pairs U) (inside H)
  let C := D.powerset.filter fun R => ∀ U ∈ T, ¬ pairs U ⊆ R
  let a := ∑ _U ∈ T, (2 : ℝ)^(-d A)
  have hL : 0 < L n := by linarith only [(L36_aux2 hn).1]
  have ha (U) (hu : U ∈ T) : U.card = A :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu).1).2
  have hc (U) (hu : U ∈ T) : ((pairs U).card : ℝ) = d A := by
    rw [pairs,Finset.card_powersetCard,ha U hu,d]
  have hd (U) (hu : U ∈ T) : pairs U ⊆ D := by
    have he := (Finset.mem_filter.mp hu).2
    exact fun e he' => Finset.mem_sdiff.mpr
      ⟨Finset.powersetCard_mono (Finset.subset_univ _) he',Finset.disjoint_left.mp he he'⟩
  have hs : 2 ≤ A := by
    exact_mod_cast (show (2 : ℝ) ≤ A by linarith only [(L41_aux35 hn h).2.1])
  have hp (U) (hu : U ∈ T) : (pairs U).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by rw [ha U hu]; exact hs)
  have hpos : C.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_⟩⟩
    intro U hu hU
    obtain ⟨e,he⟩ := hp U hu
    exact Finset.notMem_empty e (hU he)
  obtain ⟨_,_,_,_,hμ,_⟩ := L41_aux47 hn h hr
  have hw : (∑ U ∈ T, (2 : ℝ)^(-((pairs U).card : ℝ))) = a :=
    Finset.sum_congr rfl fun U hu => by rw [hc U hu]
  have hf := (L41_aux30 D T pairs hd hp).2
  have hsum : (∑ U ∈ T, (2 : ℝ)^(-((pairs U).card : ℝ)) *
      (∑ V ∈ T with V ≠ U ∧ ¬ Disjoint (pairs U) (pairs V),
       (2 : ℝ)^(-((pairs V \ pairs U).card : ℝ)))) ≤ a * ((L n)^23/n) := by
    rw [← hw,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro U hu
    exact mul_le_mul_of_nonneg_left (L41_aux53 hn h (ha U hu) T ha).1 (by positivity)
  rw [hw] at hf
  obtain ⟨hu,hl⟩ := L41_aux54 hn h hr
  change a ≤ nu n A at hu
  change nu n A-2*(eps n/1000) ≤ a at hl
  have ha' := hsum.trans ((mul_le_mul_of_nonneg_right hu (by positivity :
    0 ≤ (L n)^23/n)).trans hμ)
  exact ⟨div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hpos)) (by positivity),
    hf.trans (by linarith only [ha',hl,(L40_aux21 hn h).2.2.2.2.2.2.1])⟩
set_option maxHeartbeats 800000 in
theorem L41_aux56 (hn : cutoff ≤ n) (h : Sparse n A x)
    (hr : regular n A H) :
    pr n (fun G => family A G = H) /
      (Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A)) ≤ 1+eps n/2 := by
  let D := pairs (Finset.univ : Block n) \ inside H
  let S := (Finset.univ : Block n).powersetCard A
  let T := S.filter fun U => Disjoint (pairs U) (inside H)
  let C := D.powerset.filter fun R => ∀ U ∈ T, ¬ pairs U ⊆ R
  let Y := D.powerset.filter fun R => ∀ U ∈ S \ H, ¬ (pairs U \ inside H) ⊆ R
  have hs : 2 ≤ A := by
    exact_mod_cast (show (2 : ℝ) ≤ A by linarith only [(L41_aux35 hn h).2.1])
  have hy : Y ⊆ C := by
    intro R hR
    obtain ⟨hR,hT⟩ := Finset.mem_filter.mp hR
    refine Finset.mem_filter.mpr ⟨hR,?_⟩
    intro U hu hh
    obtain ⟨hu,hd⟩ := Finset.mem_filter.mp hu
    have hne : U ∉ H := by
      intro hU
      have hp : (pairs U).Nonempty := Finset.powersetCard_nonempty.mpr
        (by rw [(Finset.mem_powersetCard.mp hu).2]; exact hs)
      obtain ⟨e,he⟩ := hp
      exact Finset.disjoint_left.mp hd he (Finset.mem_biUnion.mpr ⟨U,hU,he⟩)
    exact hT U (Finset.mem_sdiff.mpr ⟨hu,hne⟩) (Finset.sdiff_subset.trans hh)
  obtain ⟨hc,hl⟩ := L41_aux55 hn h hr
  rw [L41_aux32 hr]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card hy)) (by positivity : 0 ≤ (2 : ℝ)^D.card))
    (Real.exp_pos _).le).trans ?_
  let z := (C.card : ℝ)/(2 : ℝ)^D.card
  change z * Real.exp (nu n A) ≤ 1+eps n/2
  change 0 < z at hc
  change Real.log z ≤ -nu n A + eps n/100 at hl
  rw [← Real.exp_log hc,← Real.exp_add]
  obtain ⟨he,he'⟩ := (L40_aux21 hn h).2.2.2.2.2.2
  refine (Real.exp_le_exp.mpr (show Real.log z + nu n A ≤ eps n/100
    by linarith only [hl])).trans ?_
  refine (Real.exp_bound_div_one_sub_of_interval (by positivity)
    (by linarith only [he'] : eps n/100 < 1)).trans ?_
  apply (div_le_iff₀ (by linarith only [he'])).mpr
  nlinarith only [he,he']
theorem L41 (hn : cutoff ≤ n) (h : Sparse n A x) (law : PoissonLaw n A)
    (u : ThinSetup n A k H j r) (hp : PlantedPhi A x H k j r) :
    (sparseTrial A k H j r).First (fibers A H) := by
  exact L41_aux22 hn h u hp (L41_aux56 hn h u.ht.1)
theorem L42_aux1 (hn : cutoff ≤ n) (h : Sparse n A x) (hr : regular n A H)
    (S : Fam n) (hs : ∀ U ∈ S, U.card = A ∧ U ∉ H) (l : ℕ) (hl : 1 ≤ l) :
    (∑ U ∈ S, ((2 : ℝ)^(-((pairs U \ inside H).card : ℝ)))^l) ≤
      (∑ _U ∈ S, ((2 : ℝ)^(-d A))^l) + eps n/1000 := by
  let T := S.filter fun U => ¬ Disjoint (pairs U) (inside H)
  have hh := L41_aux50 hn h hr T (by
    intro U hu
    obtain ⟨hu,hd⟩ := Finset.mem_filter.mp hu
    exact ⟨(hs U hu).1,(hs U hu).2,hd⟩)
  have hb := hh.trans (L41_aux47 hn h hr).2.2.2.1
  refine le_trans ?_ (add_le_add le_rfl hb)
  unfold T
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro U hu
  by_cases hd : Disjoint (pairs U) (inside H)
  · have he : pairs U \ inside H = pairs U := by
      ext e
      simp only [Finset.mem_sdiff]
      exact ⟨And.left,fun he => ⟨he,Finset.disjoint_left.mp hd he⟩⟩
    rw [if_neg (not_not.mpr hd),add_zero,he,pairs,Finset.card_powersetCard,(hs U hu).1,d]
  rw [if_pos hd]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have hi := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
    (show -((pairs U \ inside H).card : ℝ) ≤ 0 by exact neg_nonpos.mpr (Nat.cast_nonneg _))
  simpa only [pow_one] using pow_le_pow_of_le_one (by positivity) hi hl
set_option maxHeartbeats 1200000 in
theorem L42_aux2 (hn : cutoff ≤ n) (h : Sparse n A x)
    (hr : regular n A H) :
    1 - eps n/2 ≤ pr n (fun G => family A G = H) /
      (Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A)) := by
  let D := pairs (Finset.univ : Block n) \ inside H
  let S := (Finset.univ : Block n).powersetCard A
  let T := S \ H
  let E := fun U => pairs U \ inside H
  let C := D.powerset.filter fun R => ∀ U ∈ T, ¬ E U ⊆ R
  let w := (2 : ℝ)^(-d A)
  let z := (C.card : ℝ)/(2 : ℝ)^D.card
  have ht (U) (hu : U ∈ T) : U.card = A ∧ U ∉ H :=
    ⟨(Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hu).1).2,(Finset.mem_sdiff.mp hu).2⟩
  have h₁ := L40_aux21 hn h
  have he := h₁.2.2.2.2.2.2
  have hμ := (L41_aux47 hn h hr).2.2.2.2.1
  have hL : 0 < L n := by linarith only [(L36_aux2 hn).1]
  have hδ : (L n)^23/n ≤ eps n/1000 := by
    linarith only [hμ,mul_le_mul_of_nonneg_right h₁.1 (by positivity : 0 ≤ (L n)^23/n)]
  have hE (U) (_ : U ∈ T) : E U ⊆ D := by
    intro e hh
    exact Finset.mem_sdiff.mpr ⟨Finset.powersetCard_mono (Finset.subset_univ _)
      (Finset.mem_sdiff.mp hh).1,(Finset.mem_sdiff.mp hh).2⟩
  have hp (U) (hu : U ∈ T) : (E U).Nonempty := by
    have hh := L42_aux1 hn h hr {U} (by
      intro V hv; rw [Finset.mem_singleton.mp hv]; exact ht U hu) 1 le_rfl
    simp only [Finset.sum_singleton,pow_one] at hh
    by_contra hz
    have hd : pairs U \ inside H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hz
    rw [hd,Finset.card_empty,Nat.cast_zero,neg_zero,Real.rpow_zero] at hh
    linarith only [hh,L41_aux52 hn h,hδ,he.2]
  have hc : C.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_⟩⟩
    intro U hu hh
    obtain ⟨e,hE⟩ := hp U hu
    exact Finset.notMem_empty e (hh hE)
  have hz : 0 < z := div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hc)) (by positivity)
  have hv := (L41_aux30 D T E hE hp).1
  have ha := L42_aux1 hn h hr T ht 1 le_rfl
  simp only [pow_one] at ha
  have hb := L42_aux1 hn h hr T ht 2 (by decide)
  have hm : (∑ _U ∈ T, (2 : ℝ)^(-d A)) ≤ nu n A := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (show T ⊆ S from Finset.sdiff_subset) (by intros; positivity)).trans ?_
    simp [S,nu]
  have hs : (∑ _U ∈ T, ((2 : ℝ)^(-d A))^2) ≤ eps n/1000 := by
    simp only [sq,← Finset.sum_mul]
    exact (mul_le_mul hm (L41_aux52 hn h) (by positivity)
      (by linarith only [h₁.1])).trans hμ
  have hl : -nu n A - eps n/100 ≤ Real.log z := by
    refine le_trans ?_ hv
    unfold E
    linarith only [ha,hb,hm,hs,he.1]
  rw [L41_aux32 hr]
  change 1-eps n/2 ≤ z * Real.exp (nu n A)
  rw [← Real.exp_log hz,← Real.exp_add]
  exact le_trans (by linarith only [hl,he.1]) (Real.add_one_le_exp _)
theorem L42_aux3 {P Q : Fam n} {B : ℕ} (hB : 1 ≤ B) (R : Block n) :
    let cnt := fun S : Fam n => num S (fun U => U.card = B ∧ U ⊆ R)
    cnt P + cnt Q - bigJ B P Q ≤ cnt (P ∪ Q) ∧ cnt P ≤ cnt (P ∪ Q) := by
  let f := fun U : Block n => U.card = B ∧ U ⊆ R
  let S := P.filter f
  let T := Q.filter f
  let W := (P ∪ Q).filter f
  have he : S ∪ T = W := by ext; simp [S,T,W]; tauto
  have hh : ((S ∩ T).card : ℝ) ≤ bigJ B P Q := by
    have hj : bigJ B P Q = (((P ×ˢ Q).filter fun a => 3*B < 4*(a.1 ∩ a.2).card).card : ℝ) := by
      unfold bigJ num
      congr 2
      ext; simp
    rw [hj]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn (fun U => (U,U))
    · intro U hu
      obtain ⟨hs,ht⟩ := Finset.mem_inter.mp hu
      obtain ⟨hp,hf⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,(Finset.mem_filter.mp ht).1⟩,?_⟩
      change 3*B < 4*(U ∩ U).card
      rw [show U ∩ U = U by simp,hf.1]
      omega
    exact fun _ _ _ _ h => congrArg Prod.fst h
  have hp : (S.card : ℝ) ≤ W.card := Nat.cast_le.mpr
    (Finset.card_le_card (by rw [← he]; exact Finset.subset_union_left))
  have ht : (W.card : ℝ)+(S ∩ T).card = (S.card : ℝ)+T.card := by
    rw [← he]
    exact_mod_cast Finset.card_union_add_card_inter S T
  dsimp only
  have hc (C : Fam n) : num C (fun U => U.card = B ∧ U ⊆ R) = ((C.filter f).card : ℝ) := by
    unfold num f
    congr 2
    ext; simp
  rw [hc,hc,hc]
  exact ⟨by change (S.card : ℝ)+T.card-bigJ B P Q ≤ W.card; linarith only [ht,hh],hp⟩
theorem L42_aux4 {i v : Item n} (hi : i ∈ (sparseTrial A k H j r).C)
    (hv : v ∈ (sparseTrial A k H j r).C) :
    let P := i.2
    let Q := v.2
    let f := edgesIn (A-1) r
    let I := Ipair P Q
    let t := ((inside H).card : ℝ)
    let F := ((inside (H ∪ (P ∪ Q))).card : ℝ)
    F = t + 2*f - I ∧ F = t + f + ((inside Q \ (inside P ∪ inside H)).card : ℝ) := by
  obtain ⟨_,hi₁,hi₂⟩ := L39_aux3 hi
  obtain ⟨_,hv₁,hv₂⟩ := L39_aux3 hv
  have hp := L41_aux9 hi₂
  have hq := L41_aux9 hv₂
  have hd := Finset.disjoint_union_right.mpr ⟨hp,hq⟩
  dsimp only
  rw [L41_aux10, L41_aux10, Finset.card_union_of_disjoint hd, Nat.cast_add]
  have he := congrArg (Nat.cast : ℕ → ℝ)
    (Finset.card_union_add_card_inter (inside i.2) (inside v.2))
  rw [Nat.cast_add,Nat.cast_add,L41_aux11 hi₁,L41_aux11 hv₁] at he
  have hs : inside v.2 \ (inside i.2 ∪ inside H) = inside v.2 \ inside i.2 := by
    ext a
    simp only [Finset.mem_sdiff,Finset.mem_union]
    exact ⟨fun ha => ⟨ha.1,fun h => ha.2 (Or.inl h)⟩,
      fun ha => ⟨ha.1,fun h => Finset.disjoint_left.mp hq.symm ha.1 (h.resolve_left ha.2)⟩⟩
  rw [hs]
  have ht := congrArg (Nat.cast : ℕ → ℝ) (Finset.card_sdiff_add_card_inter (inside v.2) (inside i.2))
  rw [Nat.cast_add,Finset.inter_comm,L41_aux11 hv₁] at ht
  unfold Ipair
  constructor <;> linarith only [he,ht]
theorem L42_aux5 {f t I J b N V W m d₀ q cnt e g F : ℝ}
    (he : 0 < e) (hf : 0 ≤ f) (ht : 0 ≤ t) (hN : 0 < N)
    (hq : 0 ≤ q) (hqb : q*b = b^2/V)
    (hd : 0 ≤ b^2/V - b^2/W) (hg : q*g ≤ e/1000)
    (hc : 2*b - 2*g - J ≤ cnt) (hF : F = t + 2*f - I) :
    let X := -f*Real.log 2 - f^2/(2*N) - (b^2/W)/2 - b*m/d₀
    let Y := I*Real.log 2 - f^2/N - b^2/W + 2*f*I/N + 2*q*J + 2*J*m/d₀
    let a := -(F-t)*Real.log 2 - 2*(f*F/N) +
      (2 : ℝ)^2*(f^2/N + b^2/V)/2 - 2*q*cnt - (b+b-2*J)*m/d₀
    a + e/100 ≤ X + X + Y + e/10 := by
  have hh := mul_le_mul_of_nonneg_left hc hq
  have hv := div_nonneg (mul_nonneg hf ht) hN.le
  dsimp only
  rw [hF]
  linear_combination 2 * hh - 4 * hqb + 2 * hd + 4 * hg + 2 * hv + 43/500 * he.le
theorem L42_aux6 {e p y X : ℝ} (he : 0 < e) (he' : e ≤ 1/10000)
    (hp : 1-e/2 ≤ p) (hy : p*y ≤ Real.exp (X + e/10)) :
    y ≤ (1+e) * Real.exp X := by
  have hz : Real.exp (e/10) ≤ 1 + e/4 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by positivity)
      (by linarith only [he'] : e/10 < 1)).trans ?_
    apply (div_le_iff₀ (by linarith only [he'])).mpr
    nlinarith only [he,he']
  have hw : 1+e/4 ≤ p*(1+e) := by
    nlinarith only [he,he',mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 1+e)]
  apply le_of_mul_le_mul_left _ (show 0 < p by linarith only [he',hp])
  rw [Real.exp_add,mul_comm (Real.exp X)] at hy
  rw [← mul_assoc]
  exact hy.trans (mul_le_mul_of_nonneg_right (hz.trans hw) (Real.exp_pos _).le)
theorem L42_aux7 {α : Type} (S : Finset α) (P Q : α → Prop) (w : α → ℝ) (C : ℝ) :
    let Z := fun (R : α → Prop) a =>
      if R a ∧ Real.exp (w a) ≤ Real.exp C then Real.exp (w a) else 0
    let X := fun s : ℝ => av S (fun a => if P a ∧ Q a then Real.exp (s*w a) else 0)
    let y := av S (fun a => Z P a * Z Q a)
    y ≤ X 2 ∧ y ≤ Real.exp C * X 1 := by
  dsimp only [av]
  rw [← mul_div_assoc,Finset.mul_sum]
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity)
  · apply Finset.sum_le_sum
    intro a _
    by_cases h : P a ∧ Q a
    · rw [if_pos h,two_mul,Real.exp_add]
      by_cases ht : Real.exp (w a) ≤ Real.exp C
      · rw [if_pos ⟨h.1,ht⟩,if_pos ⟨h.2,ht⟩]
      simp only [ht,and_false,if_false,mul_zero]
      positivity
    by_cases hp : P a
    · have hq : ¬ Q a := fun hq => h ⟨hp,hq⟩
      simp [hq]
    simp [hp]
  apply Finset.sum_le_sum
  intro a _
  rw [one_mul]
  by_cases h : P a ∧ Q a
  · rw [if_pos h]
    by_cases ht : Real.exp (w a) ≤ Real.exp C
    · rw [if_pos ⟨h.1,ht⟩,if_pos ⟨h.2,ht⟩]
      exact mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
    simp only [ht,and_false,if_false,mul_zero]
    positivity
  by_cases hp : P a
  · have hq : ¬ Q a := fun hq => h ⟨hp,hq⟩
    simp [hq]
  simp [hp]
set_option maxHeartbeats 1400000 in
theorem L42_aux8 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) (hp : PlantedPhi A x H k j r)
    {i v : Item n} (hi : i ∈ (sparseTrial A k H j r).C)
    (hv : v ∈ (sparseTrial A k H j r).C) :
    let T := sparseTrial A k H j r
    av (fibers A H) (fun G => T.term i G * T.term v G) ≤
      (1+eps n) * (T.raw i * T.raw v * T.farCost i v) := by
  let P := i.2
  let Q := v.2
  let B := A-1
  let R := leftV H
  let V := nu R.card B
  let W := nu (n-A*j) B
  let f := edgesIn B r
  let b := (r B : ℝ)
  let q := b/V
  let h' := 2*(q*V*d B - f)/d n
  let w := fun G : Graph n => -q*(smallY B R G + A*nu n A - V) +
    h'*(edgeCount G - d n/2)
  let p := pr n (fun G => family A G = H) /
      (Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A))
  let I := Ipair P Q
  let J := bigJ B P Q
  let X := -f*Real.log 2 - f^2/(2*d n) - (b^2/W)/2 - b*n/pwr B
  let Y := I*Real.log 2 - f^2/d n - b^2/W + 2*f*I/d n + 2*q*J + 2*J*n/pwr B
  let cnt := num (P ∪ Q) (fun U => U.card = B ∧ U ⊆ R)
  let g' := ((n-A*j : ℕ) : ℝ) - R.card
  let Z := av (fibers A H) (fun G => if proper G P ∧ proper G Q then Real.exp (2*w G) else 0)
  have hB := (L40_aux27 hn h u).1
  have he := (L40_aux21 hn h).2.2.2.2.2.2
  have hq : 0 ≤ q := (L41_aux15 hn h u).2.1
  have hqb : q*b = b^2/V := by unfold q; ring
  obtain ⟨hg,hd,_,_⟩ := L41_aux16 hn h u
  obtain ⟨h₁,h₂,_⟩ := L41_aux17 u hi hB
  obtain ⟨h₃,h₄,_⟩ := L41_aux17 u hv hB
  have hc : 2*b-2*g'-J ≤ cnt := by
    apply le_trans _ (L42_aux3 (P := P) (Q := Q) hB R).1
    unfold b g' J P Q B R
    linarith only [h₂,h₄]
  have hs := (L41_aux18 hn h u hp hi Q (Or.inr ⟨v,hv,rfl⟩) 2 (by norm_num) le_rfl).1
  simp only [L41_aux12] at hs
  change num v.2 (fun U => U.card = A-1) = _ at h₃
  unfold Q at hs
  rw [h₁,h₃] at hs
  have hZ : p * Z ≤ Real.exp (X+X+Y+eps n/10) := by
    refine hs.trans (Real.exp_le_exp.mpr ?_)
    exact L42_aux5 (d₀ := pwr B) (m := (n : ℝ)) he.1 (L40_aux27 hn h u).2.2.1
      (Nat.cast_nonneg _) (L40_aux27 hn h u).2.2.2.2.2.2 hq hqb hd hg hc (L42_aux4 hi hv).1
  have hh := (L42_aux7 (fibers A H) (fun G => proper G P) (fun G => proper G Q)
    w (powN n (249/1000))).1
  apply le_trans hh
  change Z ≤ (1+eps n) * (Real.exp X * Real.exp X * Real.exp Y)
  rw [← Real.exp_add,← Real.exp_add]
  exact L42_aux6 he.1 he.2 (L42_aux2 hn h u.ht.1) hZ
theorem L42 (hn : cutoff ≤ n) (h : Sparse n A x) (law : PoissonLaw n A)
    (u : ThinSetup n A k H j r) (hp : PlantedPhi A x H k j r) :
    (sparseTrial A k H j r).Far (fibers A H) := by
  intro i hi v hv _
  exact L42_aux8 hn h u hp hi hv
theorem L43_aux0 {P Q : Fam n} (hd : disj P) (he : disj Q) (B : ℕ) :
    bigJ B P Q ≤ n := by
  let S := (P ×ˢ Q).filter fun a => 3*B < 4*(a.1 ∩ a.2).card
  have hc (a) (ha : a ∈ S) : (a.1 ∩ a.2).Nonempty := by
    have hh := (Finset.mem_filter.mp ha).2
    exact Finset.card_pos.mp (by omega)
  have hw (a : Block n × Block n) (ha : a ∈ S) : ∃ v, v ∈ a.1 ∧ v ∈ a.2 := by
    obtain ⟨v,hv⟩ := hc a ha
    exact ⟨v,Finset.mem_inter.mp hv⟩
  have heq : bigJ B P Q = (S.card : ℝ) := by
    unfold bigJ num S
    congr 2
    ext; simp
  rw [heq]
  by_cases hS : S.Nonempty
  · obtain ⟨a,ha⟩ := hS
    obtain ⟨v,hv⟩ := hc a ha
    have hne : Nonempty (Fin n) := ⟨v⟩
    choose! f hf hg using hw
    have hh : S.card ≤ (Finset.univ : Block n).card := by
      apply Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
      intro a ha b hb he'
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ha).1
      obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hb).1
      apply Prod.ext
      · by_contra h
        exact Finset.disjoint_left.mp (hd h₁ h₃ h) (hf a ha) (by rw [he']; exact hf b hb)
      by_contra h
      exact Finset.disjoint_left.mp (he h₂ h₄ h) (hg a ha) (by rw [he']; exact hg b hb)
    rw [Finset.card_fin] at hh
    exact Nat.cast_le.mpr hh
  simp [Finset.not_nonempty_iff_eq_empty.mp hS]
theorem L43_aux1 {f t b N V W m d₀ q cnt e g F J a C : ℝ}
    (he : e ≤ 1/10000) (hf : 0 ≤ f) (ht : 0 ≤ t) (ha : 0 ≤ a) (hN : 0 < N)
    (hq : 0 ≤ q) (hqb : q*b = b^2/V)
    (hd : 0 ≤ b^2/V - b^2/W) (hg : q*g ≤ e/1000)
    (hc : b-g ≤ cnt) (hF : F = t + f + a) (hb : 0 ≤ b*m/d₀)
    (hC : 2*J*m/d₀ + 2 ≤ C) :
    let X := -f*Real.log 2 - f^2/(2*N) - (b^2/W)/2 - b*m/d₀
    let Z := -(F-t)*Real.log 2 - 1*(f*F/N) +
      (1 : ℝ)^2*(f^2/N + b^2/V)/2 - 1*q*cnt - (b+b-2*J)*m/d₀
    Z + e/100 ≤ X - a*Real.log 2 + C - 1 := by
  have hh := mul_le_mul_of_nonneg_left hc hq
  have hv := div_nonneg (mul_nonneg hf (add_nonneg ht ha)) hN.le
  have he' : e/100 + e/1000 ≤ 1 := by linarith only [he]
  dsimp only
  rw [hF]
  linear_combination hh - hqb + hd / 2 + hg + hv + hb + hC + he'
theorem L43_aux2 (hn : cutoff ≤ n) (h : Sparse n A x) {J : ℝ} (hJ : J ≤ n) :
    2*J*n/pwr (A-1) + 2 ≤ powN n (249/1000) := by
  have hL := (L36_aux2 hn).1
  have hh := pow_le_pow_right₀ (show 1 ≤ L n by linarith only [hL]) (by decide : 3 ≤ 40)
  have ht := (L40_aux20 hn).trans (show powN n (1/1000) ≤ powN n (249/1000) from
    Real.rpow_le_rpow_of_exponent_le (L36_aux1 hn).1.le (by norm_num))
  have hu : 2*J*n/pwr (A-1) ≤ 4*(L n)^2 := by
    apply (div_le_iff₀ (show 0 < pwr (A-1) by unfold pwr; positivity)).mpr
    linarith only [L40_aux22 hn h,mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg n)]
  linarith only [hu,hh,ht,mul_le_mul_of_nonneg_right hL (sq_nonneg (L n)),
    one_le_pow₀ (n := 2) (by linarith only [hL] : 1 ≤ L n)]
theorem L43_aux3 {X C p y z : ℝ} (a : ℕ) (hp : 1/2 ≤ p)
    (hy : p*y ≤ Real.exp (X - a*Real.log 2 + C - 1))
    (hz : z ≤ Real.exp C * y) :
    z ≤ Real.exp X * Real.exp (2*C) * (1 / pwr a) := by
  have hh : y ≤ Real.exp (X - a*Real.log 2 + C) := by
    apply le_of_mul_le_mul_left _ (show 0 < p by linarith only [hp])
    rw [Real.exp_sub _ 1] at hy
    refine hy.trans ?_
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (by
      rw [inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le).trans hp)
      (Real.exp_pos _).le
  refine hz.trans ((mul_le_mul_of_nonneg_left hh (Real.exp_pos C).le).trans ?_)
  rw [← Real.exp_add,← Real.exp_add,show C + (X - a*Real.log 2 + C) =
    X+2*C - (a : ℝ)*Real.log 2 by ring,Real.exp_sub,Real.exp_nat_mul,
    Real.exp_log (by norm_num),pwr,← mul_div_assoc,mul_one]
theorem L43_aux4 (hn : cutoff ≤ n) (h : Sparse n A x) (law : PoissonLaw n A)
    (hr : regular n A H) :
    1/2 ≤ pr n (fun G => family A G = H) /
      (Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A)) := by
  have hh := (abs_le.mp (law H hr)).1
  have he := (L40_aux21 hn h).2.2.2.2.2.2.2
  have hp : 0 < Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A) := by positivity
  apply (le_div_iff₀ hp).mpr
  linarith only [hh,hp,mul_le_mul_of_nonneg_right he hp.le]
set_option maxHeartbeats 1300000 in
theorem L43_aux5 (hn : cutoff ≤ n) (h : Sparse n A x) (law : PoissonLaw n A)
    (u : ThinSetup n A k H j r) (hp : PlantedPhi A x H k j r)
    {i v : Item n} (hi : i ∈ (sparseTrial A k H j r).C)
    (hv : v ∈ (sparseTrial A k H j r).C) :
    let T := sparseTrial A k H j r
    av (fibers A H) (fun G => T.term i G * T.term v G) ≤
      T.raw i * T.loss * T.nearCost i v := by
  let P := i.2
  let Q := v.2
  let B := A-1
  let R := leftV H
  let V := nu R.card B
  let W := nu (n-A*j) B
  let f := edgesIn B r
  let b := (r B : ℝ)
  let q := b/V
  let h' := 2*(q*V*d B - f)/d n
  let w := fun G : Graph n => -q*(smallY B R G + A*nu n A - V) +
    h'*(edgeCount G - d n/2)
  let p := pr n (fun G => family A G = H) /
      (Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A))
  let a := (inside Q \ (inside P ∪ inside H)).card
  let J := bigJ B P Q
  let X := -f*Real.log 2 - f^2/(2*d n) - (b^2/W)/2 - b*n/pwr B
  let C := powN n (249/1000)
  let cnt := num (P ∪ Q) (fun U => U.card = B ∧ U ⊆ R)
  let g' := ((n-A*j : ℕ) : ℝ) - R.card
  let Z := av (fibers A H) (fun G => if proper G P ∧ proper G Q then Real.exp (1*w G) else 0)
  have hB := (L40_aux27 hn h u).1
  have he := (L40_aux21 hn h).2.2.2.2.2.2
  have hq : 0 ≤ q := (L41_aux15 hn h u).2.1
  have hqb : q*b = b^2/V := by unfold q; ring
  obtain ⟨hg,hd,_,_⟩ := L41_aux16 hn h u
  obtain ⟨h₁,h₂,_⟩ := L41_aux17 u hi hB
  have h₃ := (L41_aux17 u hv hB).1
  have hc : b-g' ≤ cnt := h₂.trans (L42_aux3 (P := P) (Q := Q) hB R).2
  have hJ : J ≤ n := L43_aux0 (L40_aux1 (L39_aux3 hi).2.1).1
    (L40_aux1 (L39_aux3 hv).2.1).1 B
  have hC := L43_aux2 hn h hJ
  have hs := (L41_aux18 hn h u hp hi Q (Or.inr ⟨v,hv,rfl⟩) 1 (by norm_num) (by norm_num)).1
  simp only [L41_aux12] at hs
  unfold Q at hs
  rw [h₁,h₃] at hs
  have hZ : p * Z ≤ Real.exp (X - a*Real.log 2 + C - 1) := by
    refine hs.trans (Real.exp_le_exp.mpr ?_)
    exact L43_aux1 (W := W) he.2 (L40_aux27 hn h u).2.2.1
      (Nat.cast_nonneg _) (Nat.cast_nonneg a) (L40_aux27 hn h u).2.2.2.2.2.2
      hq hqb hd hg hc (L42_aux4 hi hv).2 (by unfold pwr; positivity) hC
  exact L43_aux3 a (L43_aux4 hn h law u.ht.1) hZ
    (L42_aux7 (fibers A H) (fun G => proper G P) (fun G => proper G Q) w C).2
theorem L43 (hn : cutoff ≤ n) (h : Sparse n A x) (law : PoissonLaw n A)
    (u : ThinSetup n A k H j r) (hp : PlantedPhi A x H k j r) :
    (sparseTrial A k H j r).Close (fibers A H) := by
  intro i hi v hv _
  exact L43_aux5 hn h law u hp hi hv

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
theorem sparseStep : OMA.R_erdos_1156_R3_H2_R1.H4 := by
  intro n A x hn logN center ha hx lo hi
  have h : Sparse n A x := ⟨ha, hx, lo, hi⟩
  intro budget δ k H z hz
  obtain ⟨cat, law, j, r, ⟨hk, ht, he, hj, high, best, unused, profile⟩, hrec⟩ :=
    trialMember n A k H z hz
  have u : ThinSetup n A k H j r := ⟨hk, ht, he, hj, high, best, unused, profile⟩
  subst z
  intro C φ w Z near farCost nearCost plant cost
  have hp : PlantedPhi A x H k j r := plant
  exact L30 (sparseTrial A k H j r) (fibers A H) u.he (fun G => k < chi G)
    (L39 hn h u) (L40 hn h u) (L41 hn h law u hp)
    (L42 hn h law u hp) cost.1 (L43 hn h law u hp) cost.2

end
end OMA.S_erdos_1156
theorem OMA.solution : OMA.R_erdos_1156_R3_H2_R1.H4 := OMA.S_erdos_1156.sparseStep
