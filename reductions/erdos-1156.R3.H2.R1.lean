import OMAReductions.R_erdos_1156_R3

/- Sparse case. The first step estimates the score and reduces its upper
   tail to a question on each fiber. The second and third give estimates
   on the same trial, used in the fourth to bound that conditional tail.
   Each trial records its index set, the planted transform and its reference
   exponent, the common raw weight, the normalizing mass, the near relation
   and the two overlap costs. -/
namespace OMA.R_erdos_1156_R3_H2_R1
open Classical OMA.S_erdos_1156

lemma imageNonempty {α β γ : Type} (p : Prop) (q : Prop)
    (ok : α → β → Prop) (value : α → β → γ) :
    ∃ D : Set γ,
      (D.Nonempty ↔ p ∧ q ∧ ∃ a b, ok a b) ∧
      (∀ z, z ∈ D ↔ p ∧ q ∧ ∃ a b, ok a b ∧ z = value a b) := by
  refine ⟨{z | p ∧ q ∧ ∃ a b, ok a b ∧ z = value a b}, ⟨?_, ?_⟩, fun _ => Iff.rfl⟩
  · rintro ⟨_, hp, hq, a, b, h, _⟩
    exact ⟨hp, hq, a, b, h⟩
  · rintro ⟨hp, hq, a, b, h⟩
    exact ⟨value a b, hp, hq, a, b, h, rfl⟩

/- The set is specified extensionally. Its two descriptions let us
   construct a trial by choosing a profile, and recover a profile from
   any trial. Eligibility includes both the saddle point estimates
   and the law of the observed family, supplied in the first step. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma trialRecords (n A k : ℕ) (H : Finset (Finset (Fin n))) :
  let Graph (n : ℕ) := SimpleGraph (Fin n)
  let powN (n : ℕ) (x : ℝ) := (n : ℝ) ^ x
  let err (n : ℕ) : ℝ := min (1/100) (1 / Real.log n)
  let L (n : ℕ) : ℝ := Real.log n / Real.log 2
  let g (n : ℕ) : ℝ := 2 * L n - 2 * Real.log (L n) / Real.log 2 - 2
  let Win (n k : ℕ) : Prop :=
    2 ≤ k ∧ k ≤ n ∧ |(n : ℝ) / k - g n| ≤ 1 / Real.sqrt (L n)
  let Base (n k : ℕ) : Prop := Win n (k+1)
  let pr (n : ℕ) (A : Graph n → Prop) : ℝ :=
    ((Finset.univ.filter A).card : ℝ) / (Fintype.card (Graph n) : ℝ)
  let num {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
    ((s.filter P).card : ℝ)
  let av {α : Type} (s : Finset α) (Z : α → ℝ) : ℝ :=
    (∑ a ∈ s, Z a) / s.card
  let fiber {n : ℕ} {β : Type} (Y : Graph n → β) (b : β) :=
    Finset.univ.filter fun G => Y G = b
  let eps (n : ℕ) := err n / 100
  let Block (n : ℕ) := Finset (Fin n)
  let Fam (n : ℕ) := Finset (Block n)
  let Item (n : ℕ) := Fam n × Fam n
  let indep {n : ℕ} (G : Graph n) (U : Block n) : Prop :=
    ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v
  let proper {n : ℕ} (G : Graph n) (P : Fam n) := ∀ U ∈ P, indep G U
  let family {n : ℕ} (a : ℕ) (G : Graph n) : Fam n :=
    (fun test : Block n → Prop =>
      Finset.univ.filter fun U : Block n => U.card = a ∧ test U) (indep G)
  let unionV {n : ℕ} (P : Fam n) : Block n := P.biUnion id
  let leftV {n : ℕ} (P : Fam n) : Block n := Finset.univ \ unionV P
  let disj {n : ℕ} (P : Fam n) : Prop := (P : Set (Block n)).Pairwise Disjoint
  let d (a : ℕ) : ℝ := Nat.choose a 2
  let nu (M a : ℕ) : ℝ := (Nat.choose M a : ℝ) * (2 : ℝ) ^ (-d a)
  let pwr (a : ℕ) : ℝ := (2 : ℝ) ^ a
  let allG (n : ℕ) : Finset (Graph n) := Finset.univ
  let fibers {n : ℕ} (a : ℕ) (H : Fam n) := fiber (family a) H
  let bins {n : ℕ} (S : Block n) (k a : ℕ) : Finset (Fam n) :=
    (fun valid : Fam n → Prop =>
      Finset.univ.filter fun P : Fam n =>
        valid P ∧ unionV P = S ∧ P.card = k ∧ ∀ U ∈ P, 1 ≤ U.card ∧ U.card ≤ a) disj
  let wt (z : ℝ) (i : ℕ) : ℝ := z^i * (2 : ℝ)^(-d i) / i.factorial
  let Hpoly (c : ℕ) (z : ℝ) := ∑ i ∈ Finset.Icc 1 c, wt z i
  let distSize (c : ℕ) (z : ℝ) (i : ℕ) := wt z i / Hpoly c z
  let Saddle (M K c : ℕ) (z : ℝ) : Prop :=
    0 < z ∧ (∑ i ∈ Finset.Icc 1 c, (i : ℝ)*distSize c z i) = (M : ℝ)/K
  let zeta (M K c : ℕ) := Classical.epsilon (Saddle M K c)
  let S (M K c : ℕ) : ℝ :=
    let z := zeta M K c
    M * Real.log M - M - K * Real.log K + K + K * Real.log (Hpoly c z) - M * Real.log z
  let topCount (M K c : ℕ) : ℝ := K * distSize c (zeta M K c) c
  let Dscore (n M K c : ℕ) := S M K c - (topCount M K c)^2 / (2*nu n c)
  let Profile := ℕ → ℕ
  let shapes {n : ℕ} (R : Block n) (K c : ℕ) (r : Profile) : Finset (Fam n) :=
    (bins R K c).filter fun P => ∀ i ∈ Finset.Icc 1 c,
      (P.filter fun U => U.card = i).card = r i
  let edgesIn (c : ℕ) (r : Profile) : ℝ :=
    ∑ i ∈ Finset.Icc 1 c, (r i : ℝ) * d i
  let multiplicity (M c : ℕ) (r : Profile) : ℝ :=
    M.factorial / (∏ i ∈ Finset.Icc 1 c, (i.factorial : ℝ) ^ (r i) * (r i).factorial)
  let Rounded (n M K c : ℕ) (r : Profile) : Prop :=
    (∑ i ∈ Finset.Icc 1 c, r i) = K ∧ (∑ i ∈ Finset.Icc 1 c, i * r i) = M ∧
    (∀ i ∈ Finset.Icc 1 c, 0 < r i → |(i : ℝ) - (M : ℝ)/K| ≤ 10 * Real.sqrt (L n)) ∧
    (∀ i ∈ Finset.Icc 1 c, i ≠ M/K → i ≠ M/K+1 →
      r i = ⌊K * distSize c (zeta M K c) i⌋₊) ∧
    (∑ i ∈ Finset.Icc 1 c, |(r i : ℝ) - K * distSize c (zeta M K c) i|) ≤ (L n)^4
  let Params (n M K c : ℕ) : Prop :=
    85*n ≤ 100*M ∧ M ≤ n ∧ 0 < K ∧
    |(M : ℝ)/K - g n| ≤ 1 ∧ 13/10 ≤ (c : ℝ) - M/(K : ℝ) ∧ (c : ℝ) - M/(K : ℝ) ≤ 3
  let SubGaussian (M K c : ℕ) : Prop :=
    ∀ t : ℝ, (∑ i ∈ Finset.Icc 1 c, distSize c (zeta M K c) i *
      Real.exp (t * ((i : ℝ) - M/(K : ℝ)))) ≤ Real.exp (3*t^2/4)
  let ProfileOK (n M K c : ℕ) (r : Profile) : Prop :=
    Rounded n M K c r ∧
    |Real.log (multiplicity M c r) - edgesIn c r * Real.log 2 - S M K c| ≤ (L n)^8
  let Catalog (n : ℕ) : Prop :=
    ∀ M K c, Params n M K c → (∃! z, Saddle M K c z) ∧
      SubGaussian M K c ∧ ∃ r, ProfileOK n M K c r
  let pairs {n : ℕ} (U : Block n) := U.powersetCard 2
  let inside {n : ℕ} (P : Fam n) := P.biUnion pairs
  let absent {n : ℕ} (G : Graph n) (R : Block n) := (fun test : Block n → Prop => (pairs R).filter test) (indep G)
  let edgeCount {n : ℕ} (G : Graph n) : ℝ := (absent G Finset.univ).card
  let component {n : ℕ} (H : Fam n) (U : Block n) : Fam n :=
    H.filter fun V => Relation.ReflTransGen
      (fun X Y => X ∈ H ∧ Y ∈ H ∧ ¬ Disjoint X Y) U V
  let regular (n A : ℕ) (H : Fam n) : Prop :=
    (H.card : ℝ) ≤ 2*nu n A ∧
    (∀ U ∈ H, U.card = A ∧ (component H U).card ≤ 1100) ∧
    ∀ U ∈ H, ∀ V ∈ H, U ≠ V → (U ∩ V).card ≤ 1
  let typical (n A : ℕ) (H : Fam n) : Prop :=
    regular n A H ∧ num H (fun U => 1 < (component H U).card) ≤
      nu n A * powN n (-2/1000)
  let matchings {n : ℕ} (H : Fam n) (j : ℕ) := (fun valid : Fam n → Prop =>
      H.powerset.filter fun P => P.card = j ∧ valid P) disj
  let maxSet {n : ℕ} (H : Fam n) : Finset ℕ :=
    (Finset.range (H.card + 1)).filter fun j => (matchings H j).Nonempty
  let value {n : ℕ} (A k : ℕ) (H : Fam n) (j : ℕ) : ℝ :=
    Dscore n (n-A*j) (k-j) (A-1) + Real.log (matchings H j).card
  let sparseD {n : ℕ} (A k : ℕ) (H : Fam n) : ℝ :=
    if h : (maxSet H).Nonempty then (maxSet H).sup' h (value A k H) else 0
  let thinT (n : ℕ) := powN n (1/4)
  let PoissonLaw (n A : ℕ) : Prop :=
    ∀ H : Fam n, regular n A H →
      let m := Real.exp (-nu n A) * (2 : ℝ)^(-(H.card : ℝ)*d A)
      |pr n (fun G => family A G = H) - m| ≤ eps n * m
  let admissS {n : ℕ} (H P : Fam n) : Prop :=
    ∀ U ∈ P, (U ∩ unionV H).card ≤ 1100 ∧
      ∀ V ∈ H, (U ∩ unionV (component H V)).card ≤ 1
  let smallY {n : ℕ} (c : ℕ) (R : Block n) (G : Graph n) : ℝ :=
    num (family c G) (fun U => U ⊆ R)
  let Ipair {n : ℕ} (P Q : Fam n) : ℝ := (inside P ∩ inside Q).card
  let bigJ {n : ℕ} (c : ℕ) (P Q : Fam n) : ℝ :=
    num (P ×ˢ Q) fun UV => 3*c < 4*(UV.1 ∩ UV.2).card
  let cores {n : ℕ} (P Q : Fam n) : ℝ :=
    ∑ uv ∈ P ×ˢ Q, if 3*L n ≤ 2*((uv.1 ∩ uv.2).card : ℝ)
      then ((uv.1 ∩ uv.2).card : ℝ) else 0
  let agreeCost {n : ℕ} (H P Q : Fam n) : ℝ :=
    1 / pwr (inside Q \ (inside P ∪ inside H)).card
  let tokens {n : ℕ} (D : Finset (Fam n)) (K c : ℕ) (r : Profile)
      (ok : Fam n → Prop) : Finset (Item n) :=
    Finset.univ.filter fun i =>
      i.1 ∈ D ∧ i.2 ∈ shapes (leftV i.1) K c r ∧ ok i.2
  let forcePhi {n : ℕ} (A : ℕ) (H P : Fam n) (R : Block n) (q h : ℝ) : ℝ :=
    av ((fun test : Graph n → Prop => (allG n).filter test) (fun G => proper G (H ∪ P))) fun G =>
      if family A G = H then Real.exp (-q*smallY (A-1) R G + h*(edgeCount G - d n/2)) else 0
  let ok := fun (j : ℕ) (r : Profile) =>
    Base n k ∧ typical n A H ∧ (fibers A H).Nonempty ∧ j ∈ maxSet H ∧
    thinT n ≤ value A k H j ∧ value A k H j = sparseD A k H ∧
    ((H.card - j : ℕ) : ℝ) ≤ 2*nu n A * powN n (-1/750) ∧
    ProfileOK n (n-A*j) (k-j) (A-1) r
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
  let record := fun (j : ℕ) (r : Profile) =>
    let B := A-1
    let M := n-A*j
    let D := matchings H j
    let R := leftV H
    let N := d n
    let V := nu R.card B
    let f := edgesIn B r
    let q := (r B : ℝ)/V
    let extn := (r B : ℝ)*n/pwr B
    let lam := (r B : ℝ)^2/nu M B
    let a := Real.exp (-f*Real.log 2 - f^2/(2*N) - lam/2 - extn)
    let C := tokens D (k-j) B r (admissS H)
    let normal : ℝ := D.card * multiplicity M B r * a
    let near := fun i u : Item n => (1-Real.exp (-1000000))*M < cores i.2 u.2
    let farCost := fun i u : Item n =>
      let I := Ipair i.2 u.2
      let J := bigJ B i.2 u.2
      Real.exp (I*Real.log 2 - f^2/N - lam + 2*f*I/N + 2*q*J + 2*J*n/pwr B)
    let nearCost := fun i u : Item n => agreeCost H i.2 u.2
    (C, transform, a, normal, near, farCost, nearCost)
  ∃ D : Set (Finset (Item n) × (Fam n → Fam n → ℝ → ℝ → ℝ × ℝ) × ℝ × ℝ ×
      (Item n → Item n → Prop) × (Item n → Item n → ℝ) × (Item n → Item n → ℝ)),
    (D.Nonempty ↔ Catalog n ∧ PoissonLaw n A ∧ ∃ j r, ok j r) ∧
    (∀ z, z ∈ D ↔ Catalog n ∧ PoissonLaw n A ∧ ∃ j r, ok j r ∧ z = record j r) := by
  exact imageNonempty _ _ _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma coverScore (n : ℕ) :
  let Graph (n : ℕ) := SimpleGraph (Fin n)
  let powN (n : ℕ) (x : ℝ) := (n : ℝ) ^ x
  let width (n : ℕ) := powN n (1/100) / 3
  let err (n : ℕ) : ℝ := min (1/100) (1 / Real.log n)
  let L (n : ℕ) : ℝ := Real.log n / Real.log 2
  let g (n : ℕ) : ℝ := 2 * L n - 2 * Real.log (L n) / Real.log 2 - 2
  let Win (n k : ℕ) : Prop :=
    2 ≤ k ∧ k ≤ n ∧ |(n : ℝ) / k - g n| ≤ 1 / Real.sqrt (L n)
  let Base (n k : ℕ) : Prop := Win n (k+1)
  let Short (n k l : ℕ) : Prop :=
    Win n l ∧ k < l ∧ (l : ℝ) ≤ (k : ℝ) + 1 + powN n (1/100)
  let pr (n : ℕ) (A : Graph n → Prop) : ℝ :=
    ((Finset.univ.filter A).card : ℝ) / (Fintype.card (Graph n) : ℝ)
  let Score (n : ℕ) := Graph n → ℕ → ℝ
  let Necessary {n : ℕ} (U : Score n) (t : ℝ) : Prop :=
    pr n (fun G => Win n (chi G) ∧ U G (chi G) < -t) ≤ err n
  let Stable {n : ℕ} (U : Score n) (t : ℝ) : Prop :=
    ∀ k l, Base n k → Short n k l → ∀ G, U G l ≤ U G k + t
  let Enough {n : ℕ} (V : Score n) (t : ℝ) : Prop :=
    ∀ k, Base n k → pr n (fun G => t ≤ V G k ∧ k < chi G) ≤ err n
  let Rare {n : ℕ} (U V : Score n) (t : ℝ) : Prop :=
    ∀ k, Base n k → pr n (fun G => -2*t ≤ U G k ∧ V G k < t) ≤ err n
  ∀ (_ : pr n (fun G => ¬ Win n (chi G)) ≤ err n)
    (U V : Score n) (t : ℝ), Necessary U t → Stable U t → Enough V t → Rare U V t →
    ∀ a, probNear n a (width n) ≤ 4 * err n := by
  intro Graph powN width err L g Win Base Short pr Score Necessary Stable Enough Rare
  have L1 {A B : Graph n → Prop} (h : ∀ G, A G → B G) :
      pr n A ≤ pr n B := by
    unfold pr
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro G hG
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h G (Finset.mem_filter.mp hG).2⟩
  have L2 (A B : Graph n → Prop) :
      pr n (fun G => A G ∨ B G) ≤ pr n A + pr n B := by
    unfold pr
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Nat.cast_add, Nat.cast_le]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hG ⊢
    exact hG
  have L3 (n : ℕ) (a : ℝ) :
      probNear n a (width n) = pr n (fun G => |(chi G : ℝ) - a| < width n) := by
    unfold probNear pr
    congr 2
  have L4 {a : ℝ} (h : ∃ l : ℕ, Win n l ∧ |(l : ℝ) - a| < width n) :
      ∃ k : ℕ, Base n k ∧ ∀ l : ℕ, Win n l → |(l : ℝ) - a| < width n → Short n k l := by
    obtain ⟨hw, ha⟩ := Nat.find_spec h
    have ht := hw.1
    have he : Nat.find h - 1 + 1 = Nat.find h := by omega
    refine ⟨Nat.find h - 1, by unfold Base; rwa [he], ?_⟩
    intro l hl hl'
    have hm := Nat.find_min' h (show Win n l ∧ |(l : ℝ) - a| < width n from ⟨hl, hl'⟩)
    refine ⟨hl, by omega, ?_⟩
    have hc : ((Nat.find h - 1 : ℕ) : ℝ) + 1 = (Nat.find h : ℝ) := by exact_mod_cast he
    unfold width at ha hl'
    have hp : 0 ≤ powN n (1/100) := by unfold powN; positivity
    linarith! only [hc, hp, (abs_lt.mp ha).1, (abs_lt.mp hl').2]
  intro loc U V t nec stab suf rare a
  rw [L3]
  have he : 0 ≤ err n := by
    have hh : 0 ≤ Real.log n := by
      by_cases hn : n = 0
      · simp [hn]
      exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
    unfold err
    exact le_min (by norm_num) (by positivity)
  by_cases hi : ∃ l : ℕ, Win n l ∧ |(l : ℝ) - a| < width n
  · obtain ⟨k,hk,cover⟩ := L4 hi
    let A : Graph n → Prop := fun G => ¬ Win n (chi G)
    let B : Graph n → Prop := fun G => Win n (chi G) ∧ U G (chi G) < -t
    let C : Graph n → Prop := fun G => t ≤ V G k ∧ k < chi G
    let D : Graph n → Prop := fun G => -2*t ≤ U G k ∧ V G k < t
    have sub : ∀ G : Graph n, |(chi G : ℝ) - a| < width n →
        (A G ∨ B G) ∨ (C G ∨ D G) := by
      intro G hg
      by_cases hw : Win n (chi G)
      · have hs := cover _ hw hg
        by_cases hu : U G (chi G) < -t
        · exact Or.inl (Or.inr ⟨hw,hu⟩)
        by_cases hv : t ≤ V G k
        · exact Or.inr (Or.inl ⟨hv,hs.2.1⟩)
        exact Or.inr (Or.inr ⟨by linarith [stab _ _ hk hs G], lt_of_not_ge hv⟩)
      exact Or.inl (Or.inl hw)
    have hB : pr n B ≤ err n := nec
    have hC : pr n C ≤ err n := suf _ hk
    have hD : pr n D ≤ err n := rare _ hk
    have hA : pr n A ≤ err n := loc
    refine (L1 sub).trans ((L2 _ _).trans ?_)
    linarith [L2 A B, L2 C D]
  · refine le_trans (L1 ?_) (loc.trans (by linarith))
    exact fun G hG hw => hi ⟨chi G, hw, hG⟩

-- Score bounds and passage from fibers to the full distribution.
def H1 : Prop :=
  ∀ n A : ℕ, ∀ x : ℝ, (fun m : ℕ => 2 ^ m)^[5] 10000 ≤ n →
  let L := Real.log n / Real.log 2
  let g := 2 * L - 2 * Real.log L / Real.log 2 - 2
  |(A : ℝ) - g| ≤ 5 →
  (Nat.choose n A : ℝ) * (2 : ℝ) ^ (-((Nat.choose A 2 : ℕ) : ℝ)) = (n : ℝ) ^ x →
  504/1000 ≤ x → x ≤ 996/1000 →
  let e := min (1/100 : ℝ) (1 / Real.log n)
  let win := fun k : ℕ => 2 ≤ k ∧ k ≤ n ∧ |(n : ℝ)/k - g| ≤ 1 / Real.sqrt L
  let pr := fun P : SimpleGraph (Fin n) → Prop =>
    ((Finset.univ.filter P).card : ℝ) / Fintype.card (SimpleGraph (Fin n))
  let t := (n : ℝ) ^ (1/4 : ℝ)
  ∃ U : SimpleGraph (Fin n) → ℕ → ℝ,
    pr (fun G => ¬ win (chi G)) ≤ e ∧
    pr (fun G => win (chi G) ∧ U G (chi G) < -t) ≤ e ∧
    (∀ k l : ℕ, win (k+1) → (win l ∧ k < l ∧
      (l : ℝ) ≤ (k : ℝ) + 1 + (n : ℝ)^(1/100 : ℝ)) → ∀ G, U G l ≤ U G k + t) ∧
    (∀ k : ℕ, win (k+1) → pr (fun G => -2*t ≤ U G k ∧ U G k < t) ≤ e) ∧
    ((∀ k H, (Classical.choose (trialRecords n A k H)).Nonempty →
      let free := fun (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) =>
        ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v
      let F := fun G => (fun test : Finset (Fin n) → Prop =>
        Finset.univ.filter fun U : Finset (Fin n) => U.card = A ∧ test U) (free G)
      let slice := fun {β : Type} (Y : SimpleGraph (Fin n) → β) (b : β) =>
        Finset.univ.filter fun G => Y G = b
      let s := slice F H
      let count := fun P : SimpleGraph (Fin n) → Prop => ((s.filter P).card : ℝ)
      count (fun G => k < chi G) / s.card ≤ e / 2) →
      ∀ k : ℕ, win (k+1) → pr (fun G => t ≤ U G k ∧ k < chi G) ≤ e)

-- Conditional exponential transform for one or two completions.
def H2 : Prop :=
  ∀ n A : ℕ, ∀ x : ℝ, (fun m : ℕ => 2 ^ m)^[5] 10000 ≤ n →
  let L := Real.log n / Real.log 2
  let g := 2 * L - 2 * Real.log L / Real.log 2 - 2
  |(A : ℝ) - g| ≤ 5 →
  (Nat.choose n A : ℝ) * (2 : ℝ) ^ (-((Nat.choose A 2 : ℕ) : ℝ)) = (n : ℝ) ^ x →
  504/1000 ≤ x → x ≤ 996/1000 →
  let e := min (1/100 : ℝ) (1 / Real.log n)
  let δ := e / 100
  ∀ k H, ∀ z ∈ Classical.choose (trialRecords n A k H),
  let C := z.1
  let φ := z.2.1
  ∀ q h : ℝ, 0 ≤ q → q ≤ L^10 * (n : ℝ)^(-x) → |h| ≤ L^10/n →
    ∀ i ∈ C, ∀ Q, (Q = ∅ ∨ ∃ u ∈ C, u.2 = Q) →
    let z := φ i.2 Q q h
    z.1 ≤ Real.exp (z.2 + δ/100) ∧ (Q = ∅ → Real.exp (z.2 - δ/100) ≤ z.1)

-- Weighted overlap sums for far and near pairs.
def H3 : Prop :=
  ∀ n A : ℕ, ∀ x : ℝ, (fun m : ℕ => 2 ^ m)^[5] 10000 ≤ n →
  let L := Real.log n / Real.log 2
  let g := 2 * L - 2 * Real.log L / Real.log 2 - 2
  |(A : ℝ) - g| ≤ 5 →
  (Nat.choose n A : ℝ) * (2 : ℝ) ^ (-((Nat.choose A 2 : ℕ) : ℝ)) = (n : ℝ) ^ x →
  504/1000 ≤ x → x ≤ 996/1000 →
  let e := min (1/100 : ℝ) (1 / Real.log n)
  let δ := e / 100
  ∀ k H, ∀ z ∈ Classical.choose (trialRecords n A k H),
  let C := z.1
  let w := z.2.2.1
  let Z := z.2.2.2.1
  let near := z.2.2.2.2.1
  let farCost := z.2.2.2.2.2.1
  let nearCost := z.2.2.2.2.2.2
  (∑ i ∈ C, ∑ v ∈ C with ¬ near i v, w * w * farCost i v) ≤ (1+δ) * Z^2 ∧
  (∀ i ∈ C, (∑ v ∈ C with near i v, nearCost i v) ≤ Real.exp ((n : ℝ)^(1/10 : ℝ)))

-- Second moment on a fiber, conditional on both estimates.
def H4 : Prop :=
  ∀ n A : ℕ, ∀ x : ℝ, (fun m : ℕ => 2 ^ m)^[5] 10000 ≤ n →
  let L := Real.log n / Real.log 2
  let g := 2 * L - 2 * Real.log L / Real.log 2 - 2
  |(A : ℝ) - g| ≤ 5 →
  (Nat.choose n A : ℝ) * (2 : ℝ) ^ (-((Nat.choose A 2 : ℕ) : ℝ)) = (n : ℝ) ^ x →
  504/1000 ≤ x → x ≤ 996/1000 →
  let e := min (1/100 : ℝ) (1 / Real.log n)
  let δ := e / 100
  ∀ k H, ∀ z ∈ Classical.choose (trialRecords n A k H),
  let C := z.1
  let φ := z.2.1
  let w := z.2.2.1
  let Z := z.2.2.2.1
  let near := z.2.2.2.2.1
  let farCost := z.2.2.2.2.2.1
  let nearCost := z.2.2.2.2.2.2
  (∀ q h : ℝ, 0 ≤ q → q ≤ L^10 * (n : ℝ)^(-x) → |h| ≤ L^10/n →
    ∀ i ∈ C, ∀ Q, (Q = ∅ ∨ ∃ u ∈ C, u.2 = Q) →
    let z := φ i.2 Q q h
    z.1 ≤ Real.exp (z.2 + δ/100) ∧ (Q = ∅ → Real.exp (z.2 - δ/100) ≤ z.1)) →
  ((∑ i ∈ C, ∑ v ∈ C with ¬ near i v, w * w * farCost i v) ≤ (1+δ) * Z^2 ∧
  (∀ i ∈ C, (∑ v ∈ C with near i v, nearCost i v) ≤ Real.exp ((n : ℝ)^(1/10 : ℝ)))) →
    let free := fun (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) =>
      ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v
    let F := fun G => (fun test : Finset (Fin n) → Prop =>
      Finset.univ.filter fun U : Finset (Fin n) => U.card = A ∧ test U) (free G)
    let slice := fun {β : Type} (Y : SimpleGraph (Fin n) → β) (b : β) =>
      Finset.univ.filter fun G => Y G = b
    let s := slice F H
    let count := fun P : SimpleGraph (Fin n) → Prop => ((s.filter P).card : ℝ)
    count (fun G => k < chi G) / s.card ≤ e / 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_erdos_1156_R3.H2 := by
  intro score planted costs moment n A x hn ha hx lo hi a
  obtain ⟨U, loc, nec, stab, rare, finish⟩ := score n A x hn ha hx lo hi
  refine coverScore n loc U U ((n : ℝ)^(1/4 : ℝ)) nec stab (finish ?_) rare a
  rintro k H ⟨z, hm⟩
  exact moment n A x hn ha hx lo hi k H z hm
    (planted n A x hn ha hx lo hi k H z hm)
    (costs n A x hn ha hx lo hi k H z hm)

end OMA.R_erdos_1156_R3_H2_R1
