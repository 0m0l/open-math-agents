import OMAStatements.S_erdos_1156

/- Reduction R3 of erdos-1156: a depth-two route over the same lemmas as R2.
   It joins R2 with its nested reduction R2.H3.R1, so the dense case is split here.
   H1: the regime split of R2.H1 together with the dense high score alternative of R2.H3.R1.H1.
   H2: the sparse regime bound of R2.H2.
   H3: the dense obstruction bound of R2.H3.R1.H2, given six estimates.
   H4: those estimates for each eligible profile, as in R2.H3.R1.H3.
   The three uniqueness lemmas below are those of R2.H3.R1, unchanged. -/

namespace OMA.R_erdos_1156_R3

open Classical OMA.S_erdos_1156

set_option maxHeartbeats 1800000 in
lemma packingScore (n b : ℕ) (p₀ : ℝ) :
    ∃! w : SimpleGraph (Fin n) → ℕ → ℝ, w = (
      have indep (G : (SimpleGraph (Fin n))) (U : (Finset (Fin n))) : Prop :=
        ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v
      have family (a : ℕ) (G : (SimpleGraph (Fin n))) : (Finset (Finset (Fin n))) :=
        Finset.univ.filter fun U => U.card = a ∧ indep G U
      have unionV (P : (Finset (Finset (Fin n)))) : (Finset (Fin n)) := P.biUnion id
      have leftV (P : (Finset (Finset (Fin n)))) : (Finset (Fin n)) := Finset.univ \ unionV P
      have disj (P : (Finset (Finset (Fin n)))) : Prop := (P : Set ((Finset (Fin n)))).Pairwise Disjoint
      have d (a : ℕ) : ℝ := Nat.choose a 2
      have wt (z : ℝ) (i : ℕ) : ℝ := z^i * (2 : ℝ)^(-d i) / i.factorial
      have Hpoly (c : ℕ) (z : ℝ) := ∑ i ∈ Finset.Icc 1 c, wt z i
      have distSize (c : ℕ) (z : ℝ) (i : ℕ) := wt z i / Hpoly c z
      have Saddle (M K c : ℕ) (z : ℝ) : Prop :=
        0 < z ∧ (∑ i ∈ Finset.Icc 1 c, (i : ℝ)*distSize c z i) = (M : ℝ)/K
      have zeta (M K c : ℕ) := Classical.epsilon (Saddle M K c)
      have S (M K c : ℕ) : ℝ :=
        let z := zeta M K c
        M * Real.log M - M - K * Real.log K + K + K * Real.log (Hpoly c z) - M * Real.log z
      have available (b : ℕ) (H : (Finset (Finset (Fin n)))) := H ∪
        (Finset.univ.filter fun U : (Finset (Fin n)) => U.card = b+1 ∧ U.powersetCard b ⊆ H)
      have packs (b : ℕ) (H : (Finset (Finset (Fin n)))) (p : ℝ) :=
        (available b H).powerset.filter fun P => disj P ∧ ((unionV P).card : ℝ) ≤ p*n
      have logWt (b k : ℕ) (P : (Finset (Finset (Fin n)))) := S (leftV P).card (k-P.card) (b-1)
      have ZZ (b k : ℕ) (H : (Finset (Finset (Fin n)))) (p : ℝ) :=
        ∑ P ∈ packs b H p, Real.exp (logWt b k P)
      have Zscore (b : ℕ) (p : ℝ) : ((SimpleGraph (Fin n)) → ℕ → ℝ) := fun G k => Real.log (ZZ b k (family b G) p)
      Zscore b p₀) := by
  exact ⟨_, rfl, fun _ h => h⟩

set_option maxHeartbeats 1800000 in
lemma eligibleProfiles (n b k : ℕ) (y p₀ : ℝ) (H : Finset (Finset (Fin n))) :
    ∃! w : Set (ℕ × ℕ × (ℕ → ℕ)), w = (
      have powN (n : ℕ) (x : ℝ) := (n : ℝ) ^ x
      have err (n : ℕ) : ℝ := min (1/100) (1 / Real.log n)
      have L (n : ℕ) : ℝ := Real.log n / Real.log 2
      have g (n : ℕ) : ℝ := 2 * L n - 2 * Real.log (L n) / Real.log 2 - 2
      have Win (n k : ℕ) : Prop :=
        2 ≤ k ∧ k ≤ n ∧ |(n : ℝ) / k - g n| ≤ 1 / Real.sqrt (L n)
      have Base (n k : ℕ) : Prop := Win n (k+1)
      have num {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
        ((s.filter P).card : ℝ)
      have mass {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
        num s P / s.card
      have av {α : Type} (s : Finset α) (Z : α → ℝ) : ℝ :=
        (∑ a ∈ s, Z a) / s.card
      have fiber {β : Type} (Y : (SimpleGraph (Fin n)) → β) (b : β) :=
        Finset.univ.filter fun G => Y G = b
      have eps (n : ℕ) := err n / 100
      have indep (G : (SimpleGraph (Fin n))) (U : (Finset (Fin n))) : Prop :=
        ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v
      have family (a : ℕ) (G : (SimpleGraph (Fin n))) : (Finset (Finset (Fin n))) :=
        Finset.univ.filter fun U => U.card = a ∧ indep G U
      have unionV (P : (Finset (Finset (Fin n)))) : (Finset (Fin n)) := P.biUnion id
      have leftV (P : (Finset (Finset (Fin n)))) : (Finset (Fin n)) := Finset.univ \ unionV P
      have disj (P : (Finset (Finset (Fin n)))) : Prop := (P : Set ((Finset (Fin n)))).Pairwise Disjoint
      have d (a : ℕ) : ℝ := Nat.choose a 2
      have nu (M a : ℕ) : ℝ := (Nat.choose M a : ℝ) * (2 : ℝ) ^ (-d a)
      have pwr (a : ℕ) : ℝ := (2 : ℝ) ^ a
      have fibers (a : ℕ) (H : (Finset (Finset (Fin n)))) := fiber (family a) H
      have wt (z : ℝ) (i : ℕ) : ℝ := z^i * (2 : ℝ)^(-d i) / i.factorial
      have Hpoly (c : ℕ) (z : ℝ) := ∑ i ∈ Finset.Icc 1 c, wt z i
      have distSize (c : ℕ) (z : ℝ) (i : ℕ) := wt z i / Hpoly c z
      have Saddle (M K c : ℕ) (z : ℝ) : Prop :=
        0 < z ∧ (∑ i ∈ Finset.Icc 1 c, (i : ℝ)*distSize c z i) = (M : ℝ)/K
      have zeta (M K c : ℕ) := Classical.epsilon (Saddle M K c)
      have S (M K c : ℕ) : ℝ :=
        let z := zeta M K c
        M * Real.log M - M - K * Real.log K + K + K * Real.log (Hpoly c z) - M * Real.log z
      have edgesIn (c : ℕ) (r : (ℕ → ℕ)) : ℝ :=
        ∑ i ∈ Finset.Icc 1 c, (r i : ℝ) * d i
      have multiplicity (M c : ℕ) (r : (ℕ → ℕ)) : ℝ :=
        M.factorial / (∏ i ∈ Finset.Icc 1 c, (i.factorial : ℝ) ^ (r i) * (r i).factorial)
      have Rounded (n M K c : ℕ) (r : (ℕ → ℕ)) : Prop :=
        (∑ i ∈ Finset.Icc 1 c, r i) = K ∧ (∑ i ∈ Finset.Icc 1 c, i * r i) = M ∧
        (∀ i ∈ Finset.Icc 1 c, 0 < r i → |(i : ℝ) - (M : ℝ)/K| ≤ 10 * Real.sqrt (L n)) ∧
        (∀ i ∈ Finset.Icc 1 c, i ≠ M/K → i ≠ M/K+1 →
          r i = ⌊K * distSize c (zeta M K c) i⌋₊) ∧
        (∑ i ∈ Finset.Icc 1 c, |(r i : ℝ) - K * distSize c (zeta M K c) i|) ≤ (L n)^4
      have Params (n M K c : ℕ) : Prop :=
        85*n ≤ 100*M ∧ M ≤ n ∧ 0 < K ∧
        |(M : ℝ)/K - g n| ≤ 1 ∧ 13/10 ≤ (c : ℝ) - M/(K : ℝ) ∧ (c : ℝ) - M/(K : ℝ) ≤ 3
      have SubGaussian (M K c : ℕ) : Prop :=
        ∀ t : ℝ, (∑ i ∈ Finset.Icc 1 c, distSize c (zeta M K c) i *
          Real.exp (t * ((i : ℝ) - M/(K : ℝ)))) ≤ Real.exp (3*t^2/4)
      have ProfileOK (n M K c : ℕ) (r : (ℕ → ℕ)) : Prop :=
        Rounded n M K c r ∧
        |Real.log (multiplicity M c r) - edgesIn c r * Real.log 2 - S M K c| ≤ (L n)^8
      have Catalog (n : ℕ) : Prop :=
        ∀ M K c, Params n M K c → (∃! z, Saddle M K c z) ∧
          SubGaussian M K c ∧ ∃ r, ProfileOK n M K c r
      have allOn {ι : Type} (p : ι → ℝ) (U : Finset ι) := ∏ e ∈ U, p e
      have probBits {ι : Type} [Fintype ι] (p : ι → ℝ) (Q : Finset ι → Prop) : ℝ :=
        ∑ R ∈ Finset.univ with Q R, allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e))
      have avoids {ι : Type} {m : ℕ} (E : Fin m → Finset ι) (R : Finset ι) :=
        ∀ j, ¬ E j ⊆ R
      have BitLoss : Prop :=
        ∀ (α : Type) [Fintype α] (p : α → ℝ) (_ : ∀ e, 0 ≤ p e ∧ p e < 1)
          (m : ℕ) (E : Fin m → Finset α) (_ : ∀ i, (E i).Nonempty) (U : Finset α)
          (D : Finset (Fin m)), (∀ i ∈ D, ¬ Disjoint (E i) U) →
          let C := probBits p (avoids E)
          let change := allOn p U - probBits p (fun R => U ⊆ R ∧ avoids E R) / C
          let N := Finset.univ.filter fun i => ¬ Disjoint (E i) U
          let q := fun i => allOn p (E i \ U)
          let r := ∑ i ∈ D, q i
          let s := ∑ i ∈ N \ D, q i
          let loss := ∑ i ∈ D, q i *
            (∑ j ∈ Finset.univ with j ≠ i ∧ ¬ Disjoint (E j) (U ∪ E i),
              allOn p (E j \ (U ∪ E i)))
          let cov := ∑ i ∈ D, (allOn p (U ∪ E i) - allOn p U * allOn p (E i))
          0 ≤ change ∧ change ≤ allOn p U * (r+s) ∧
          |change-cov| ≤ 10*allOn p U*(s + r^2 + loss)
      have pairs (U : (Finset (Fin n))) := U.powersetCard 2
      have inside (P : (Finset (Finset (Fin n)))) := P.biUnion pairs
      have available (b : ℕ) (H : (Finset (Finset (Fin n)))) := H ∪
        (Finset.univ.filter fun U : (Finset (Fin n)) => U.card = b+1 ∧ U.powersetCard b ⊆ H)
      have packs (b : ℕ) (H : (Finset (Finset (Fin n)))) (p : ℝ) :=
        (available b H).powerset.filter fun P => disj P ∧ ((unionV P).card : ℝ) ≤ p*n
      have logWt (b k : ℕ) (P : (Finset (Finset (Fin n)))) := S (leftV P).card (k-P.card) (b-1)
      have ZZ (b k : ℕ) (H : (Finset (Finset (Fin n)))) (p : ℝ) :=
        ∑ P ∈ packs b H p, Real.exp (logWt b k P)
      have bigT (n : ℕ) := powN n (21/100)
      have tests (b : ℕ) (H : (Finset (Finset (Fin n)))) := (Finset.univ : (Finset (Fin n))).powersetCard b \ H
      have free (H : (Finset (Finset (Fin n)))) (U : (Finset (Fin n))) := pairs U \ inside H
      have exceptional (b : ℕ) (H : (Finset (Finset (Fin n)))) :=
        (tests b H).filter fun U => 2 ≤ (pairs U ∩ inside H).card
      have fair (F : (Finset (Finset (Fin n)))) := 1 / pwr F.card
      have RegularB (b : ℕ) (y : ℝ) (H : (Finset (Finset (Fin n)))) : Prop :=
        (∀ v : Fin n, num (inside H) (fun e => v ∈ e) ≤ powN n (max 0 y + 1/10000)) ∧
        (H.card : ℝ) ≤ powN n (1+y+1/10000) ∧
        (∑ U ∈ exceptional b H, fair (free H U)) ≤ powN n (56/100)
      have bias (b : ℕ) (H : (Finset (Finset (Fin n)))) (e : (Finset (Fin n))) :=
        2*mass (fibers b H) (fun G => indep G e) - 1
      have theta (n b : ℕ) := nu n b * d b / d n
      have bitTilt (b : ℕ) (H : (Finset (Finset (Fin n)))) : Prop :=
        let D := free H Finset.univ
        (∑ e ∈ D, |bias b H e + theta n b|) ≤ powN n (105/100) ∧
        ∀ h : (Finset (Fin n)) → ℝ, (∀ e ∈ D, |h e| ≤ (L n)^6/n) →
          |Real.log (av (fibers b H) (fun G =>
              Real.exp (∑ e ∈ D, if indep G e then h e else 0))) -
            (∑ e ∈ D, (h e*(1+bias b H e)/2 + (h e)^2/8))| ≤ eps n/100
      have goodPack (b : ℕ) (H P : (Finset (Finset (Fin n)))) : Prop :=
        (-(powN n (109/100)) ≤ ∑ e ∈ pairs (leftV P), bias b H e) ∧
        num H (fun U => 68*b ≤ 100*(U \ leftV P).card ∧ ∀ V ∈ P, ¬ U ⊆ V) ≤ powN n (6/100)
      have chosen (b _k : ℕ) (y : ℝ) (H : (Finset (Finset (Fin n)))) :=
        (packs b H (p₀)).filter (goodPack b H)
      have HalfGood (b k : ℕ) (y : ℝ) (H : (Finset (Finset (Fin n)))) : Prop :=
        ZZ b k H (p₀)/2 ≤ ∑ P ∈ chosen b k y H, Real.exp (logWt b k P)
      have Good (b k : ℕ) (y : ℝ) (H : (Finset (Finset (Fin n)))) : Prop :=
        RegularB b y H ∧ ((available b H \ H).card : ℝ) ≤ powN n (53/100) ∧ HalfGood b k y H
      have retained (b k : ℕ) (y : ℝ) (H : (Finset (Finset (Fin n)))) (M K : ℕ) :=
        (chosen b k y H).filter fun P => (leftV P).card = M ∧ P.card + K = k
      {t : ℕ × ℕ × (ℕ → ℕ) |
        let M := t.1
        let K := t.2.1
        let r := t.2.2
        Base n k ∧ (fibers b H).Nonempty ∧ Good b k y H ∧
          (retained b k y H M K).Nonempty ∧ Params n M K (b-1) ∧
          bigT n - 4*Real.log n ≤ Real.log (retained b k y H M K).card + S M K (b-1) ∧
          ProfileOK n M K (b-1) r ∧
          bitTilt b H ∧ BitLoss ∧ Catalog n}) := by
  exact ⟨_, rfl, fun _ h => h⟩

set_option maxHeartbeats 1800000 in
lemma trialData (n b k : ℕ) (y p₀ : ℝ) (H : Finset (Finset (Fin n))) (M K : ℕ) (r : ℕ → ℕ) :
    ∃! w : (
      let F := Finset (Finset (Fin n))
      let I := F × F
      let G := SimpleGraph (Fin n)
      (Finset I × (I → G → ℝ) × (I → ℝ) × ℝ) ×
      ((I → I → Prop) × (I → I → ℝ) × (I → I → ℝ)) ×
      (ℝ × ℝ) × Finset G), w = (
      have powN (n : ℕ) (x : ℝ) := (n : ℝ) ^ x
      have L (n : ℕ) : ℝ := Real.log n / Real.log 2
      have num {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
        ((s.filter P).card : ℝ)
      have mass {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
        num s P / s.card
      have av {α : Type} (s : Finset α) (Z : α → ℝ) : ℝ :=
        (∑ a ∈ s, Z a) / s.card
      have fiber {β : Type} (Y : (SimpleGraph (Fin n)) → β) (b : β) :=
        Finset.univ.filter fun G => Y G = b
      have indep (G : (SimpleGraph (Fin n))) (U : (Finset (Fin n))) : Prop :=
        ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v
      have proper (G : (SimpleGraph (Fin n))) (P : (Finset (Finset (Fin n)))) := ∀ U ∈ P, indep G U
      have family (a : ℕ) (G : (SimpleGraph (Fin n))) : (Finset (Finset (Fin n))) :=
        Finset.univ.filter fun U => U.card = a ∧ indep G U
      have unionV (P : (Finset (Finset (Fin n)))) : (Finset (Fin n)) := P.biUnion id
      have leftV (P : (Finset (Finset (Fin n)))) : (Finset (Fin n)) := Finset.univ \ unionV P
      have disj (P : (Finset (Finset (Fin n)))) : Prop := (P : Set ((Finset (Fin n)))).Pairwise Disjoint
      have d (a : ℕ) : ℝ := Nat.choose a 2
      have nu (M a : ℕ) : ℝ := (Nat.choose M a : ℝ) * (2 : ℝ) ^ (-d a)
      have pwr (a : ℕ) : ℝ := (2 : ℝ) ^ a
      have fibers (a : ℕ) (H : (Finset (Finset (Fin n)))) := fiber (family a) H
      have bins (S : (Finset (Fin n))) (k a : ℕ) : Finset ((Finset (Finset (Fin n)))) :=
        Finset.univ.filter fun P =>
          disj P ∧ unionV P = S ∧ P.card = k ∧ ∀ U ∈ P, 1 ≤ U.card ∧ U.card ≤ a
      have shapes (R : (Finset (Fin n))) (K c : ℕ) (r : (ℕ → ℕ)) : Finset ((Finset (Finset (Fin n)))) :=
        (bins R K c).filter fun P => ∀ i ∈ Finset.Icc 1 c,
          (P.filter fun U => U.card = i).card = r i
      have edgesIn (c : ℕ) (r : (ℕ → ℕ)) : ℝ :=
        ∑ i ∈ Finset.Icc 1 c, (r i : ℝ) * d i
      have multiplicity (M c : ℕ) (r : (ℕ → ℕ)) : ℝ :=
        M.factorial / (∏ i ∈ Finset.Icc 1 c, (i.factorial : ℝ) ^ (r i) * (r i).factorial)
      have pairs (U : (Finset (Fin n))) := U.powersetCard 2
      have inside (P : (Finset (Finset (Fin n)))) := P.biUnion pairs
      have Ipair (P Q : (Finset (Finset (Fin n)))) : ℝ := (inside P ∩ inside Q).card
      have cores (P Q : (Finset (Finset (Fin n)))) : ℝ :=
        ∑ uv ∈ P ×ˢ Q, if 3*L n ≤ 2*((uv.1 ∩ uv.2).card : ℝ)
          then ((uv.1 ∩ uv.2).card : ℝ) else 0
      have agreeCost (H P Q : (Finset (Finset (Fin n)))) : ℝ :=
        1 / pwr (inside Q \ (inside P ∪ inside H)).card
      have tokens (D : Finset ((Finset (Finset (Fin n))))) (K c : ℕ) (r : (ℕ → ℕ))
          (ok : (Finset (Finset (Fin n))) → Prop) : Finset (((Finset (Finset (Fin n))) × (Finset (Finset (Fin n))))) :=
        Finset.univ.filter fun i =>
          i.1 ∈ D ∧ i.2 ∈ shapes (leftV i.1) K c r ∧ ok i.2
      have available (b : ℕ) (H : (Finset (Finset (Fin n)))) := H ∪
        (Finset.univ.filter fun U : (Finset (Fin n)) => U.card = b+1 ∧ U.powersetCard b ⊆ H)
      have packs (b : ℕ) (H : (Finset (Finset (Fin n)))) (p : ℝ) :=
        (available b H).powerset.filter fun P => disj P ∧ ((unionV P).card : ℝ) ≤ p*n
      have tests (b : ℕ) (H : (Finset (Finset (Fin n)))) := (Finset.univ : (Finset (Fin n))).powersetCard b \ H
      have free (H : (Finset (Finset (Fin n)))) (U : (Finset (Fin n))) := pairs U \ inside H
      have exceptional (b : ℕ) (H : (Finset (Finset (Fin n)))) :=
        (tests b H).filter fun U => 2 ≤ (pairs U ∩ inside H).card
      have ordinary (b : ℕ) (H : (Finset (Finset (Fin n)))) := tests b H \ exceptional b H
      have fair (F : (Finset (Finset (Fin n)))) := 1 / pwr F.card
      have bias (b : ℕ) (H : (Finset (Finset (Fin n)))) (e : (Finset (Fin n))) :=
        2*mass (fibers b H) (fun G => indep G e) - 1
      have theta (n b : ℕ) := nu n b * d b / d n
      have localTheta (b : ℕ) (H : (Finset (Finset (Fin n)))) (e : (Finset (Fin n))) :=
        ∑ U ∈ ordinary b H with e ∈ free H U, fair (free H U)
      have penalty (b : ℕ) (H : (Finset (Finset (Fin n)))) (e : (Finset (Fin n))) :=
        localTheta b H e * (1-(d b-1)*theta n b) + (theta n b)^2/2
      have capOK (H P : (Finset (Finset (Fin n)))) : Prop := ∀ U ∈ P, (pairs U ∩ inside H).card ≤ 4
      have partWeight (b : ℕ) (H P : (Finset (Finset (Fin n)))) : ℝ :=
        if capOK H P then
          ∏ e ∈ inside P, if e ∈ inside H then (2 : ℝ) else Real.exp (-penalty b H e)
        else 0
      have normalizer (b : ℕ) (H : (Finset (Finset (Fin n)))) (K : ℕ) (r : (ℕ → ℕ)) (R : (Finset (Fin n))) :=
        av (shapes R K (b-1) r) (partWeight b H)
      have star (U : (Finset (Fin n))) (v : Fin n) := pairs (insert v U) \ pairs U
      have stars (c : ℕ) (H P : (Finset (Finset (Fin n)))) :=
        (P ×ˢ (Finset.univ : (Finset (Fin n)))).filter fun uv =>
          uv.1.card = c ∧ uv.2 ∉ uv.1 ∧ Disjoint (pairs (insert uv.2 uv.1)) (inside H)
      have admB (b : ℕ) (H P : (Finset (Finset (Fin n)))) : Prop :=
        let W := inside P \ inside H
        let E := exceptional b H
        capOK H P ∧ Ipair H P ≤ powN n (55/100) ∧
        (∑ U ∈ E with ¬ Disjoint (free H U) W, fair (free H U \ W)) ≤ powN n (-1/10) ∧
        (∑ uv ∈ stars (b-1) H P,
           ∑ U ∈ E with ¬ Disjoint (free H U) (star uv.1 uv.2),
             fair (free H U ∪ star uv.1 uv.2)) ≤ powN n (-1/10)
      have goodPack (b : ℕ) (H P : (Finset (Finset (Fin n)))) : Prop :=
        (-(powN n (109/100)) ≤ ∑ e ∈ pairs (leftV P), bias b H e) ∧
        num H (fun U => 68*b ≤ 100*(U \ leftV P).card ∧ ∀ V ∈ P, ¬ U ⊆ V) ≤ powN n (6/100)
      have chosen (b _k : ℕ) (y : ℝ) (H : (Finset (Finset (Fin n)))) :=
        (packs b H (p₀)).filter (goodPack b H)
      have retained (b k : ℕ) (y : ℝ) (H : (Finset (Finset (Fin n)))) (M K : ℕ) :=
        (chosen b k y H).filter fun P => (leftV P).card = M ∧ P.card + K = k
      have clean (c : ℕ) (H : (Finset (Finset (Fin n)))) (R : (Finset (Fin n))) :=
        (R.powersetCard c).filter fun U => Disjoint (pairs U) (inside H)
      have centerB (b : ℕ) (H : (Finset (Finset (Fin n)))) (R : (Finset (Fin n))) :=
        ∑ V ∈ clean (b-1) H R, ∑ U ∈ ordinary b H,
          (fair (pairs V ∪ free H U) - fair (pairs V) * fair (free H U))
      have domainTilt (b : ℕ) (H : (Finset (Finset (Fin n)))) (R : (Finset (Fin n))) (q h : ℝ) (G : (SimpleGraph (Fin n))) :=
        let a := (clean (b-1) H R).card / pwr (Nat.choose (b-1) 2)
        let l := h * (∑ e ∈ free H R, (1+bias b H e)/2) - q*a + q*centerB b H R
        Real.exp (h * num (free H R) (indep G) - q * num (clean (b-1) H R) (indep G) - l)
      have countIn (c : ℕ) (P : (Finset (Finset (Fin n)))) (R : (Finset (Fin n))) :=
        num P (fun U => U.card = c ∧ U ⊆ R)
      let c := b-1
      let D := retained b k y H M K
      let N := d M
      let V := nu M c
      let f := edgesIn c r
      let q := if y ≤ 46/100 then (r c : ℝ)/V else 0
      let h := 2*(q*V*d c-f)/N
      let xi := -f/N
      let a := Real.exp (-f*Real.log 2 - f^2/(2*N) - (r c : ℝ)^2/(2*V) - r c*n/pwr c)
      let normal := fun i : (Finset (Finset (Fin n)) × Finset (Finset (Fin n))) => normalizer b H K r (leftV i.1)
      ((tokens D K c r (admB b H),
          (fun i G => if proper G i.2 then
            min (domainTilt b H (leftV i.1) q h G) (Real.exp (powN n (1/5))) / normal i else 0),
          (fun i => a * partWeight b H i.2 / normal i),
          D.card * multiplicity M c r * a),
        ((fun i u => 98/100*(M : ℝ) < cores i.2 u.2),
          (fun i u =>
            let R := leftV i.1
            let T := leftV u.1
            let l := (R ∩ T).card
            let I := Ipair i.2 u.2
            Real.exp (I*(Real.log 2 + powN n (-45/100)) +
              xi^2*d l + q^2*nu l c +
              xi*(((inside i.2 ∩ pairs T).card : ℝ) + (inside u.2 ∩ pairs R).card) -
              q*(countIn c i.2 T + countIn c u.2 R))),
          (fun i u => agreeCost H i.2 u.2)),
        (Real.exp (2*powN n (1/5)), Real.exp (powN n (1/10))),
        fibers b H)) := by
  exact ⟨_, rfl, fun _ h => h⟩

def H1 : Prop :=
  (∀ n : ℕ, (fun m : ℕ => 2 ^ m)^[5] 10000 ≤ n →
    (∃ A : ℕ, ∃ x : ℝ,
      |(A : ℝ) - (2 * (Real.log n / Real.log 2) -
        2 * Real.log (Real.log n / Real.log 2) / Real.log 2 - 2)| ≤ 5 ∧
      (Nat.choose n A : ℝ) * (2 : ℝ) ^ (-((Nat.choose A 2 : ℕ) : ℝ)) = (n : ℝ) ^ x ∧
      504/1000 ≤ x ∧ x ≤ 996/1000) ∨
    (∃ b : ℕ, ∃ y : ℝ,
      |(b : ℝ) - (2 * (Real.log n / Real.log 2) -
        2 * Real.log (Real.log n / Real.log 2) / Real.log 2 - 2)| ≤ 5 ∧
      (Nat.choose n b : ℝ) * (2 : ℝ) ^ (-((Nat.choose b 2 : ℕ) : ℝ)) = (n : ℝ) ^ (1 + y) ∧
      -1/100 ≤ y ∧ y ≤ 51/100)) ∧
  (∀ n b : ℕ, ∀ y : ℝ, (fun m : ℕ => 2 ^ m)^[5] 10000 ≤ n →
      |(b : ℝ) - (2 * (Real.log n / Real.log 2) -
        2 * Real.log (Real.log n / Real.log 2) / Real.log 2 - 2)| ≤ 5 →
      (Nat.choose n b : ℝ) * (2 : ℝ) ^ (-((Nat.choose b 2 : ℕ) : ℝ)) = (n : ℝ) ^ (1 + y) →
      -1/100 ≤ y → y ≤ 51/100 →
    let p : ℝ := ((if y ≤ 75/1000 then 54 else if y ≤ 16/100 then 77 else
      if y ≤ 25/100 then 89 else if y ≤ 33/100 then 102 else
      if y ≤ 40/100 then 118 else if y ≤ 46/100 then 128 else 140 : ℕ) : ℝ)/1000 + 2/1000
    let l := Real.log n / Real.log 2
    let base := fun k : ℕ => 2 ≤ k+1 ∧ k+1 ≤ n ∧
      |(n : ℝ) / (↑(k+1 : ℕ) : ℝ) - (2*l - 2*Real.log l / Real.log 2 - 2)| ≤ 1/Real.sqrt l
    let z := (packingScore n b p).exists.choose
    let pr := fun A : SimpleGraph (Fin n) → Prop =>
      ((Finset.univ.filter A).card : ℝ) / (Fintype.card (SimpleGraph (Fin n)) : ℝ)
    let bad := fun k : ℕ => pr (fun G => (n : ℝ)^(21/100 : ℝ) ≤ z G k ∧ k < chi G)
    let δ := min (1/100 : ℝ) (1 / Real.log n)
    ∀ a : ℝ,
      let q := probNear n a ((n : ℝ) ^ (1/100 : ℝ) / 3)
      q ≤ δ ∨ ∃ k, base k ∧ q ≤ 3*δ + bad k)

def H2 : Prop :=
  ∀ n A : ℕ, ∀ x : ℝ, (fun m : ℕ => 2 ^ m)^[5] 10000 ≤ n →
    |(A : ℝ) - (2 * (Real.log n / Real.log 2) -
      2 * Real.log (Real.log n / Real.log 2) / Real.log 2 - 2)| ≤ 5 →
    (Nat.choose n A : ℝ) * (2 : ℝ) ^ (-((Nat.choose A 2 : ℕ) : ℝ)) = (n : ℝ) ^ x →
    504/1000 ≤ x → x ≤ 996/1000 →
    ∀ a : ℝ, OMA.S_erdos_1156.probNear n a ((n : ℝ) ^ (1/100 : ℝ) / 3) ≤
      4 * min (1/100) (1 / Real.log n)

def H3 : Prop :=
  ∀ n b:ℕ,∀ y:ℝ,(fun m:ℕ=> 2 ^ m)^[5] 10000≤n→
      |(b:ℝ) - (2 * (Real.log n / Real.log 2) -
        2 * Real.log (Real.log n / Real.log 2) / Real.log 2 - 2)|≤5→
      (Nat.choose n b:ℝ) * (2:ℝ) ^ (-((Nat.choose b 2:ℕ):ℝ))=(n:ℝ) ^ (1+y)→
      -1/100≤y→y≤51/100→
    let p:ℝ:=((if y≤75/1000 then 54 else if y≤16/100 then 77 else
      if y≤25/100 then 89 else if y≤33/100 then 102 else
      if y≤40/100 then 118 else if y≤46/100 then 128 else 140:ℕ):ℝ)/1000+2/1000
    (∀ (k:ℕ) (H:Finset (Finset (Fin n))) (M K:ℕ) (r:ℕ→ℕ),
      (M,K,r) ∈ (eligibleProfiles n b k y p H).exists.choose→
      let w:=(trialData n b k y p H M K r).exists.choose
      let C:=w.1.1
      let term:=w.1.2.1
      let raw:=w.1.2.2.1
      let norm:=w.1.2.2.2
      let near:=w.2.1.1
      let farCost:=w.2.1.2.1
      let nearCost:=w.2.1.2.2
      let loss:=w.2.2.1.1
      let cap:=w.2.2.1.2
      let s:=w.2.2.2
      let av:=fun f:SimpleGraph (Fin n)→ℝ=> (∑ G ∈ s,f G) / s.card
      let e:=min (1/100:ℝ) (1/Real.log n)/100
      (0 < norm∧0≤loss∧0≤cap∧loss*cap≤e*norm∧
       (∀ i ∈ C,0≤raw i)∧(1-e)*norm≤∑ i ∈ C,raw i∧(∑ i ∈ C,raw i)≤norm)∧
      (∀ i ∈ C,(1-e)*raw i≤av (term i))∧
      (∀ i ∈ C,∀ j ∈ C,near i j→
       av (fun G=> term i G * term j G)≤raw i * loss * nearCost i j)∧
      (∀ i ∈ C,∀ j ∈ C,¬near i j→
       av (fun G=> term i G * term j G)≤(1+e)*(raw i * raw j * farCost i j))∧
      ((∑ i ∈ C,∑ j ∈ C with ¬near i j,raw i * raw j * farCost i j)≤(1+e)*norm^2)∧
      (∀ i ∈ C,(∑ j ∈ C with near i j,nearCost i j)≤cap))→
    let l:=Real.log n / Real.log 2
    let base:=fun k:ℕ=> 2≤k+1∧k+1≤n∧
      |(n:ℝ) / (↑(k+1:ℕ):ℝ) - (2*l - 2*Real.log l / Real.log 2 - 2)|≤1/Real.sqrt l
    let z:=(packingScore n b p).exists.choose
    let pr:=fun A:SimpleGraph (Fin n)→Prop=>
      ((Finset.univ.filter A).card:ℝ) / (Fintype.card (SimpleGraph (Fin n)):ℝ)
    let bad:=fun k:ℕ=> pr (fun G=> (n:ℝ)^(21/100:ℝ)≤z G k∧k < chi G)
    let δ:=min (1/100:ℝ) (1 / Real.log n)
    ∀ k,base k→bad k≤δ

def H4 : Prop :=
  ∀ n b : ℕ, ∀ y : ℝ, (fun m : ℕ => 2 ^ m)^[5] 10000 ≤ n →
      |(b : ℝ) - (2 * (Real.log n / Real.log 2) -
        2 * Real.log (Real.log n / Real.log 2) / Real.log 2 - 2)| ≤ 5 →
      (Nat.choose n b : ℝ) * (2 : ℝ) ^ (-((Nat.choose b 2 : ℕ) : ℝ)) = (n : ℝ) ^ (1 + y) →
      -1/100 ≤ y → y ≤ 51/100 →
    let p : ℝ := ((if y ≤ 75/1000 then 54 else if y ≤ 16/100 then 77 else
      if y ≤ 25/100 then 89 else if y ≤ 33/100 then 102 else
      if y ≤ 40/100 then 118 else if y ≤ 46/100 then 128 else 140 : ℕ) : ℝ)/1000 + 2/1000
    ∀ (k : ℕ) (H : Finset (Finset (Fin n))) (M K : ℕ) (r : ℕ → ℕ),
      (M,K,r) ∈ (eligibleProfiles n b k y p H).exists.choose →
      let w := (trialData n b k y p H M K r).exists.choose
      let C := w.1.1
      let term := w.1.2.1
      let raw := w.1.2.2.1
      let norm := w.1.2.2.2
      let near := w.2.1.1
      let farCost := w.2.1.2.1
      let nearCost := w.2.1.2.2
      let loss := w.2.2.1.1
      let cap := w.2.2.1.2
      let s := w.2.2.2
      let av := fun f : SimpleGraph (Fin n) → ℝ => (∑ G ∈ s, f G) / s.card
      let e := min (1/100 : ℝ) (1/Real.log n)/100
      (0 < norm ∧ 0 ≤ loss ∧ 0 ≤ cap ∧ loss*cap ≤ e*norm ∧
       (∀ i ∈ C, 0 ≤ raw i) ∧ (1-e)*norm ≤ ∑ i ∈ C, raw i ∧ (∑ i ∈ C, raw i) ≤ norm) ∧
      (∀ i ∈ C, (1-e)*raw i ≤ av (term i)) ∧
      (∀ i ∈ C, ∀ j ∈ C, near i j →
       av (fun G => term i G * term j G) ≤ raw i * loss * nearCost i j) ∧
      (∀ i ∈ C, ∀ j ∈ C, ¬near i j →
       av (fun G => term i G * term j G) ≤ (1+e)*(raw i * raw j * farCost i j)) ∧
      ((∑ i ∈ C, ∑ j ∈ C with ¬near i j, raw i * raw j * farCost i j) ≤ (1+e)*norm^2) ∧
      (∀ i ∈ C, (∑ j ∈ C with near i j, nearCost i j) ≤ cap)

open Filter in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_erdos_1156.main := by
  intro k1 h2 k3 k4
  unfold H1 at k1
  obtain ⟨h1, q1⟩ := k1
  -- the composition of R2.H3.R1: from its H1 (q1), H2 (k3) and H3 (k4) to R2.H3
  have h3 : ∀ n b : ℕ, ∀ y : ℝ, (fun m : ℕ => 2 ^ m)^[5] 10000 ≤ n →
      |(b : ℝ) - (2 * (Real.log n / Real.log 2) -
        2 * Real.log (Real.log n / Real.log 2) / Real.log 2 - 2)| ≤ 5 →
      (Nat.choose n b : ℝ) * (2 : ℝ) ^ (-((Nat.choose b 2 : ℕ) : ℝ)) = (n : ℝ) ^ (1 + y) →
      -1/100 ≤ y → y ≤ 51/100 →
      ∀ a : ℝ, OMA.S_erdos_1156.probNear n a ((n : ℝ) ^ (1/100 : ℝ) / 3) ≤
        4 * min (1/100) (1 / Real.log n) := by
    intro n b y hn hb he hl hu a
    have hs := k3 n b y hn hb he hl hu (k4 n b y hn hb he hl hu)
    rcases q1 n b y hn hb he hl hu a with h | ⟨k,hk,h⟩
    · have hm : 0 ≤ min (1/100 : ℝ) (1/Real.log n) := by
        have ht : 0 ≤ Real.log n := by
          by_cases hz : n = 0
          · simp [hz]
          exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hz)
        exact le_min (by norm_num) (by positivity)
      exact h.trans (le_mul_of_one_le_left hm (by norm_num))
    · refine h.trans ((add_le_add le_rfl (hs k hk)).trans ?_)
      exact le_of_eq (by ring)
  -- the composition of R2: from R2.H1 (h1), R2.H2 (h2) and R2.H3 (h3) to the target
  unfold H2 at h2
  have key : ∀ n : ℕ, (fun m : ℕ => 2 ^ m)^[5] 10000 ≤ n → ∀ a : ℝ,
      OMA.S_erdos_1156.probNear n a ((n : ℝ) ^ (1/100 : ℝ) / 3) ≤
        4 * min (1/100) (1 / Real.log n) := by
    intro n hn a
    rcases h1 n hn with ⟨A, x, s1, s2, s3, s4⟩ | ⟨b, y, d1, d2, d3, d4⟩
    · exact h2 n A x hn s1 s2 s3 s4 a
    · exact h3 n b y hn d1 d2 d3 d4 a
  have hw : Tendsto (fun n : ℕ => (n : ℝ) ^ (1/100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).comp tendsto_natCast_atTop_atTop
  refine ⟨fun n : ℕ => (n : ℝ) ^ (1/100 : ℝ) / 3, hw.atTop_div_const (by norm_num : (0 : ℝ) < 3), ?_⟩
  intro f
  filter_upwards [eventually_ge_atTop ((fun m : ℕ => 2 ^ m)^[5] 10000)] with n hn
  show OMA.S_erdos_1156.probNear n (f n) ((n : ℝ) ^ (1/100 : ℝ) / 3) < 1 / 2
  have h := key n hn (f n)
  have he : min (1/100 : ℝ) (1 / Real.log n) ≤ 1/100 := min_le_left _ _
  linarith

end OMA.R_erdos_1156_R3
