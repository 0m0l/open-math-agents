import OMAReductions.R_erdos_1156_R3

namespace OMA.R_erdos_1156_R3_H4_R1

open Classical OMA.S_erdos_1156
open OMA.R_erdos_1156_R3 (eligibleProfiles trialData)

/- A controlled profile satisfies the normalizer and forcing estimates.
   H1 proves these controls and the scale bounds. H2 proves the first
   and close pair estimates, H3 the far pair estimate, and H4 the two
   deterministic sums. -/

set_option maxHeartbeats 1800000 in
lemma controlledProfiles (n b : ℕ) (H : Finset (Finset (Fin n))) :
    ∃! w : Set (ℕ × ℕ × (ℕ → ℕ)), w = (
      have powN (n : ℕ) (x : ℝ) := (n : ℝ) ^ x
      have err (n : ℕ) : ℝ := min (1/100) (1 / Real.log n)
      have L (n : ℕ) : ℝ := Real.log n / Real.log 2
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
      have disj (P : (Finset (Finset (Fin n)))) : Prop := (P : Set ((Finset (Fin n)))).Pairwise Disjoint
      have d (a : ℕ) : ℝ := Nat.choose a 2
      have nu (M a : ℕ) : ℝ := (Nat.choose M a : ℝ) * (2 : ℝ) ^ (-d a)
      have pwr (a : ℕ) : ℝ := (2 : ℝ) ^ a
      have allG (n : ℕ) : Finset ((SimpleGraph (Fin n))) := Finset.univ
      have fibers (a : ℕ) (H : (Finset (Finset (Fin n)))) := fiber (family a) H
      have bins (S : (Finset (Fin n))) (k a : ℕ) : Finset ((Finset (Finset (Fin n)))) :=
        Finset.univ.filter fun P =>
          disj P ∧ unionV P = S ∧ P.card = k ∧ ∀ U ∈ P, 1 ≤ U.card ∧ U.card ≤ a
      have shapes (R : (Finset (Fin n))) (K c : ℕ) (r : (ℕ → ℕ)) : Finset ((Finset (Finset (Fin n)))) :=
        (bins R K c).filter fun P => ∀ i ∈ Finset.Icc 1 c,
          (P.filter fun U => U.card = i).card = r i
      have edgesIn (c : ℕ) (r : (ℕ → ℕ)) : ℝ :=
        ∑ i ∈ Finset.Icc 1 c, (r i : ℝ) * d i
      have pairs (U : (Finset (Fin n))) := U.powersetCard 2
      have inside (P : (Finset (Finset (Fin n)))) := P.biUnion pairs
      have absent (G : (SimpleGraph (Fin n))) (R : (Finset (Fin n))) := (pairs R).filter (indep G)
      have Ipair (P Q : (Finset (Finset (Fin n)))) : ℝ := (inside P ∩ inside Q).card
      have bigJ (c : ℕ) (P Q : (Finset (Finset (Fin n)))) : ℝ :=
        num (P ×ˢ Q) fun UV => 3*c < 4*(UV.1 ∩ UV.2).card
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
      have Normal (b : ℕ) (H : (Finset (Finset (Fin n)))) (M K : ℕ) (r : (ℕ → ℕ)) : Prop :=
        ∀ R : (Finset (Fin n)), R.card = M →
          let a := normalizer b H K r R
          0 < a ∧ edgesIn (b-1) r / d M * (∑ e ∈ pairs R, bias b H e) - powN n (7/100)
            ≤ Real.log a
      have likelihood (p : (Finset (Fin n)) → ℝ) (G : (SimpleGraph (Fin n))) :=
        ∏ e ∈ pairs (Finset.univ : (Finset (Fin n))), if indep G e then p e else 1-p e
      have avoidMass (b : ℕ) (H W : (Finset (Finset (Fin n)))) (p : (Finset (Fin n)) → ℝ) :=
        ∑ G ∈ allG n with (∀ U ∈ tests b H, ¬ free H U ⊆ (absent G Finset.univ ∪ W)),
          likelihood p G
      have ratioAvoid (b : ℕ) (H W : (Finset (Finset (Fin n)))) (p : (Finset (Fin n)) → ℝ) :=
        avoidMass b H W p / avoidMass b H ∅ p
      have Legal (b : ℕ) (H : (Finset (Finset (Fin n)))) (M K : ℕ) (r : (ℕ → ℕ)) (P : (Finset (Finset (Fin n)))) : Prop :=
        admB b H P ∧ ∃ R : (Finset (Fin n)), R.card = M ∧ P ∈ shapes R K (b-1) r
      have Forcing (b : ℕ) (H : (Finset (Finset (Fin n)))) (M K : ℕ) (r : (ℕ → ℕ)) : Prop :=
        ∀ p : (Finset (Fin n)) → ℝ, (∀ e, |p e - 1/2| ≤ (L n)^6/n) →
        ∀ P, Legal b H M K r P →
          let W := inside P \ inside H
          let e := (r (b-1) : ℝ)*n / pwr (b-1)
          let z := -(∑ a ∈ W, penalty b H a) - e
          Real.exp (z - eps n/100) ≤ ratioAvoid b H W p ∧
          ratioAvoid b H W p ≤ Real.exp (z + eps n/100) ∧
          ∀ Q, Legal b H M K r Q →
            let U := W ∪ (inside Q \ inside H)
            ratioAvoid b H U p ≤ Real.exp (-(∑ a ∈ U, penalty b H a) - 2*e +
              bigJ (b-1) P Q * powN n (-9/10) + eps n/100)
      {t : ℕ × ℕ × (ℕ → ℕ) |
        Normal b H t.1 t.2.1 t.2.2 ∧ Forcing b H t.1 t.2.1 t.2.2}) := by
  exact ⟨_, rfl, fun _ h => h⟩

def H1 : Prop :=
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
      (M,K,r) ∈ (controlledProfiles n b H).exists.choose ∧
      (0 < norm ∧ 0 ≤ loss ∧ 0 ≤ cap ∧ loss*cap ≤ e*norm ∧
       (∀ i ∈ C, 0 ≤ raw i) ∧ (1-e)*norm ≤ ∑ i ∈ C, raw i ∧ (∑ i ∈ C, raw i) ≤ norm)

def H2 : Prop :=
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
      (M,K,r) ∈ (controlledProfiles n b H).exists.choose →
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
      (∀ i ∈ C, (1-e)*raw i ≤ av (term i)) ∧
      (∀ i ∈ C, ∀ j ∈ C, near i j →
       av (fun G => term i G * term j G) ≤ raw i * loss * nearCost i j)

def H3 : Prop :=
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
      (M,K,r) ∈ (controlledProfiles n b H).exists.choose →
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
      (∀ i ∈ C, ∀ j ∈ C, ¬near i j →
       av (fun G => term i G * term j G) ≤ (1+e)*(raw i * raw j * farCost i j))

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
      (M,K,r) ∈ (controlledProfiles n b H).exists.choose →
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
      ((∑ i ∈ C, ∑ j ∈ C with ¬near i j, raw i * raw j * farCost i j) ≤ (1+e)*norm^2) ∧
      (∀ i ∈ C, (∑ j ∈ C with near i j, nearCost i j) ≤ cap)

theorem main : H1 → H2 → H3 → H4 → OMA.R_erdos_1156_R3.H4 := by
  intro h₁ h₂ h₃ h₄ n b y hn hb he hl hu p k H M K r h
  have a := h₁ n b y hn hb he hl hu k H M K r h
  have d := h₂ n b y hn hb he hl hu k H M K r h a.1
  have f := h₃ n b y hn hb he hl hu k H M K r h a.1
  have s := h₄ n b y hn hb he hl hu k H M K r h a.1
  exact ⟨a.2, d.1, d.2, f, s⟩

end OMA.R_erdos_1156_R3_H4_R1
