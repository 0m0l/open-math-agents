import OMAReductions.R_erdos_1156_R3_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-1156.R2.H2.R1.H3.lean (via LTS Wiki)
-- This step has word for word the same statement as step erdos-1156.R2.H2.R1.H3,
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
def Trial.FarSum (T : Trial n) : Prop :=
  (∑ i ∈ T.C, ∑ j ∈ T.C with ¬ T.near i j, T.raw i * T.raw j * T.farCost i j)
    ≤ (1+eps n)*T.norm^2
def Trial.CloseSum (T : Trial n) : Prop :=
  ∀ i ∈ T.C, (∑ j ∈ T.C with T.near i j, T.nearCost i j) ≤ T.cap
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
theorem L44_aux1 {X Y : Type} [Fintype Y] (i j : X ↪ Y) :
    ∃ p : Equiv.Perm Y, ∀ x, p (i x) = j x := by
  let a := Equiv.ofInjective i i.injective
  let b := Equiv.ofInjective j j.injective
  let e := a.symm.trans b
  refine ⟨e.extendSubtype, fun x => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (i x) (show i x ∈ Set.range i from ⟨x, rfl⟩)]
  change (b (a.symm (a x))).val = j x
  rw [a.symm_apply_apply]
  rfl
set_option maxHeartbeats 800000 in
theorem L44_aux2 {Y Z I : Type} [Fintype Y] [Fintype Z] [Fintype I]
    (S : Block n) (G : Fam n) (sub : unionV G ⊆ S)
    (v : I → ℕ) (m : ∀ i, Fin (v i) → Y)
    (f : Z → (Y ≃ ↥S)) (inj : Function.Injective f)
    (hit : ∀ z (W : ↥G), ∃ i, ∀ x : ↥W.val, ∃ l, (f z (m i l)).val = x.val) :
    Fintype.card Z * S.card.descFactorial (unionV G).card ≤
      S.card.factorial * ∏ W ∈ G, ∑ i, (v i).descFactorial W.card := by
  by_cases hz : Nonempty Z
  · let V := ↥(unionV G)
    let inc : V ↪ ↥S := ⟨fun x => ⟨x.val, sub x.property⟩,
      fun _ _ e => Subtype.ext (congrArg (fun t : ↥S => t.val) e)⟩
    choose p hp using fun d : V ↪ ↥S => L44_aux1 inc d
    have aux (z : Z) (W : ↥G) :
        ∃ w : Σ i, ↥W.val ↪ Fin (v i), ∀ x : ↥W.val, (f z (m w.1 (w.2 x))).val = x.val := by
      obtain ⟨i,hi⟩ := hit z W
      choose l hl using hi
      refine ⟨⟨i, l, ?_⟩, hl⟩
      intro x y e
      apply Subtype.ext
      rw [← hl x, ← hl y, e]
    choose w hw using aux
    let code (z : Z) (W : ↥G) (x : ↥W.val) := m (w z W).1 ((w z W).2 x)
    let F (t : Z × (V ↪ ↥S)) :
        (Y ≃ ↥S) × (∀ W : ↥G, Σ i, ↥W.val ↪ Fin (v i)) :=
      ((f t.1).trans (p t.2), w t.1)
    have hi : Function.Injective F := by
      rintro ⟨a,d⟩ ⟨b,e⟩ h
      have h₁ : (f a).trans (p d) = (f b).trans (p e) := congrArg Prod.fst h
      have h₂ : w a = w b := congrArg Prod.snd h
      have hd : d = e := by
        apply Function.Embedding.ext
        intro x
        obtain ⟨W,hW,hx⟩ := Finset.mem_biUnion.mp x.property
        let U : ↥G := ⟨W,hW⟩
        let y : ↥U.val := ⟨x.val,hx⟩
        have same : code a U y = code b U y := by unfold code; rw [h₂]
        have rel (z : Z) : f z (code z U y) = inc x := Subtype.ext (hw z U y)
        have heq := congrArg (fun g : Y ≃ ↥S => g (code a U y)) h₁
        change p d (f a (code a U y)) = p e (f b (code a U y)) at heq
        rw [rel a, same, rel b, hp, hp] at heq
        exact heq
      subst e
      have hab : a = b := by
        apply inj
        apply Equiv.ext
        intro y
        exact (p d).injective
          (congrArg (fun g : Y ≃ ↥S => g y) h₁)
      subst b
      rfl
    have h := Fintype.card_le_of_injective F hi
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_equiv (f hz.some),
        Fintype.card_congr (f hz.some), Fintype.card_pi, Fintype.card_embedding_eq] at h
    simp only [V, Fintype.card_sigma, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_coe] at h
    rw [← Finset.prod_finset_coe (fun W : Block n => ∑ i, (v i).descFactorial W.card) G]
    exact h
  · have : IsEmpty Z := ⟨fun z => hz ⟨z⟩⟩
    simp
set_option maxHeartbeats 2000000 in
theorem L44_aux3 (S : Block n) (K c : ℕ) (r : Profile)
    (C : Finset (Fam n)) (hC : C ⊆ shapes S K c r) (G : Fam n)
    (sub : unionV G ⊆ S)
    (hit : ∀ Q ∈ C, ∀ W ∈ G, ∃ U ∈ Q, W ⊆ U) :
    (C.card * (∏ i ∈ Finset.Icc 1 c, i.factorial ^ r i * (r i).factorial)) *
        S.card.descFactorial (unionV G).card ≤
      S.card.factorial * ∏ W ∈ G, ∑ i ∈ Finset.Icc 1 c, r i * i.descFactorial W.card := by
  let I := ↥(Finset.Icc 1 c)
  let J := Σ i : I, Fin (r i.val)
  let v := fun j : J => j.1.val
  let Y := Σ j : J, Fin (v j)
  let T (Q : ↥C) (i : I) := Q.val.filter fun U => U.card = i.val
  let B (Q : ↥C) := ∀ i : I, Fin (r i.val) ≃ ↥(T Q i)
  let U (Q : ↥C) (b : B Q) (j : J) := (b j.1 j.2).val
  let Z := Σ Q : ↥C, Σ b : B Q, ∀ j : J, Fin (v j) ≃ ↥(U Q b j)
  have hshape (Q : ↥C) := hC Q.property
  simp only [shapes, bins, Finset.mem_filter, Finset.mem_univ, true_and] at hshape
  have binsQ (Q : ↥C) := (hshape Q).1
  have sizeT (Q : ↥C) (i : I) : (T Q i).card = r i.val :=
    (hshape Q).2 i.val i.property
  have hU (Q : ↥C) (b : B Q) (j : J) :
      U Q b j ∈ Q.val ∧ (U Q b j).card = v j :=
    Finset.mem_filter.mp (b j.1 j.2).property
  have rangeU (Q : ↥C) (b : B Q) (W : Block n) :
      W ∈ Q.val ↔ ∃ j, U Q b j = W := by
    constructor
    · intro hW
      let i : I := ⟨W.card, Finset.mem_Icc.mpr ((binsQ Q).2.2.2 W hW)⟩
      let t : ↥(T Q i) := ⟨W, Finset.mem_filter.mpr ⟨hW,rfl⟩⟩
      exact ⟨⟨i,(b i).symm t⟩, congrArg Subtype.val ((b i).apply_symm_apply t)⟩
    · rintro ⟨j,rfl⟩
      exact (hU Q b j).1
  have injU (Q : ↥C) (b : B Q) : Function.Injective (U Q b) := by
    rintro ⟨i,s⟩ ⟨k,t⟩ h
    have hi : i = k := Subtype.ext (show v ⟨i,s⟩ = v ⟨k,t⟩ by
      rw [← (hU Q b ⟨i,s⟩).2, ← (hU Q b ⟨k,t⟩).2, h])
    subst k
    have e : s = t := (b i).injective (Subtype.ext h)
    rw [e]
  have subU (Q : ↥C) (b : B Q) (j : J) : U Q b j ⊆ S := by
    rw [← (binsQ Q).2.1]
    exact Finset.subset_biUnion_of_mem id (hU Q b j).1
  let a (z : Z) (y : Y) : ↥S :=
    ⟨(z.2.2 y.1 y.2).val, subU z.1 z.2.1 y.1 (z.2.2 y.1 y.2).property⟩
  have hj (z : Z) (j : J) (x : Fin n) :
      x ∈ U z.1 z.2.1 j ↔ ∃ l, (a z ⟨j,l⟩).val = x := by
    constructor
    · intro hx
      let t : ↥(U z.1 z.2.1 j) := ⟨x,hx⟩
      exact ⟨(z.2.2 j).symm t, congrArg Subtype.val ((z.2.2 j).apply_symm_apply t)⟩
    · rintro ⟨l,rfl⟩
      exact (z.2.2 j l).property
  have bij (z : Z) : Function.Bijective (a z) := by
    constructor
    · rintro ⟨j,l⟩ ⟨j',l'⟩ h
      have e : j = j' := by
        apply injU z.1 z.2.1
        by_contra ne
        have hd := (binsQ z.1).1 (hU z.1 z.2.1 j).1 (hU z.1 z.2.1 j').1 ne
        exact Finset.disjoint_left.mp hd ((hj z j _).mpr ⟨l,rfl⟩)
          ((hj z j' _).mpr ⟨l',congrArg Subtype.val h.symm⟩)
      subst j'
      have e' : l = l' := (z.2.2 j).injective (Subtype.ext (congrArg (fun t : ↥S => t.val) h))
      rw [e']
    · intro x
      have hx : x.val ∈ unionV z.1.val := by rw [(binsQ z.1).2.1]; exact x.property
      obtain ⟨W,hW,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨j,rfl⟩ := (rangeU z.1 z.2.1 W).mp hW
      obtain ⟨l,hl⟩ := (hj z j x.val).mp hx
      exact ⟨⟨j,l⟩,Subtype.ext hl⟩
  let f (z : Z) := Equiv.ofBijective (a z) (bij z)
  have inj : Function.Injective f := by
    intro z z' e
    have same (j : J) : U z.1 z.2.1 j = U z'.1 z'.2.1 j := by
      ext x
      rw [hj z, hj z']
      change (∃ l, (f z ⟨j,l⟩).val = x) ↔ (∃ l, (f z' ⟨j,l⟩).val = x)
      rw [e]
    have eqQ : z.1 = z'.1 := by
      apply Subtype.ext
      ext W
      rw [rangeU z.1 z.2.1, rangeU z'.1 z'.2.1]
      simp only [same]
    rcases z with ⟨Q,b,l⟩
    rcases z' with ⟨Q',b',l'⟩
    change Q = Q' at eqQ
    subst Q'
    have eqB : b = b' := by
      funext i
      apply Equiv.ext
      intro s
      exact Subtype.ext (same ⟨i,s⟩)
    subst b'
    have eqL : l = l' := by
      funext j
      apply Equiv.ext
      intro t
      exact Subtype.ext (congrArg (fun g : Y ≃ ↥S => (g ⟨j,t⟩).val) e)
    rw [eqL]
  have hf (z : Z) (W : ↥G) : ∃ j, ∀ x : ↥W.val, ∃ l, (f z ⟨j,l⟩).val = x.val := by
    obtain ⟨V,hV,hWV⟩ := hit z.1.val z.1.property W.val W.property
    obtain ⟨j,rfl⟩ := (rangeU z.1 z.2.1 V).mp hV
    exact ⟨j,fun x => (hj z j x.val).mp (hWV x.property)⟩
  have h := L44_aux2 S G sub v (fun j t => (⟨j,t⟩ : Y)) f inj hf
  have count (W : Block n) : (∑ j, (v j).descFactorial W.card) =
      ∑ i ∈ Finset.Icc 1 c, r i * i.descFactorial W.card := by
    rw [Fintype.sum_sigma, ← Finset.sum_finset_coe
      (fun i => r i * i.descFactorial W.card) (Finset.Icc 1 c)]
    simp only [v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    rfl
  have cardB (Q : ↥C) :
      Fintype.card (B Q) = ∏ i ∈ Finset.Icc 1 c, (r i).factorial := by
    rw [Fintype.card_pi, ← Finset.prod_finset_coe (fun i => (r i).factorial) (Finset.Icc 1 c)]
    apply Finset.prod_congr rfl
    intro i _
    have e : Fin (r i.val) ≃ ↥(T Q i) := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe, sizeT])
    rw [Fintype.card_equiv e, Fintype.card_fin]
  have cardL (Q : ↥C) (b : B Q) :
      Fintype.card (∀ j, Fin (v j) ≃ ↥(U Q b j)) =
        ∏ i ∈ Finset.Icc 1 c, i.factorial ^ r i := by
    rw [Fintype.card_pi, Fintype.prod_sigma, ← Finset.prod_finset_coe
      (fun i => i.factorial ^ r i) (Finset.Icc 1 c)]
    apply Finset.prod_congr rfl
    intro i _
    rw [show i.val.factorial ^ r i.val = ∏ _ : Fin (r i.val), i.val.factorial by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
    apply Finset.prod_congr rfl
    intro s _
    have e : Fin (v ⟨i,s⟩) ≃ ↥(U Q b ⟨i,s⟩) := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe, (hU Q b ⟨i,s⟩).2])
    rw [Fintype.card_equiv e, Fintype.card_fin]
  have cardZ : Fintype.card Z =
      C.card * (∏ i ∈ Finset.Icc 1 c, i.factorial ^ r i * (r i).factorial) := by
    rw [Fintype.card_sigma, Finset.prod_mul_distrib]
    simp only [Fintype.card_sigma, cardL, Finset.sum_const, Finset.card_univ, cardB,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_id]
    ring
  simp only [count, cardZ] at h
  exact h
theorem L44_aux4 (S : Block n) (K c : ℕ) (r : Profile)
    (C : Finset (Fam n)) (hC : C ⊆ shapes S K c r) (G : Fam n)
    (sub : unionV G ⊆ S)
    (hit : ∀ Q ∈ C, ∀ W ∈ G, ∃ U ∈ Q, W ⊆ U) :
    (C.card : ℝ) ≤ multiplicity S.card c r *
      ((∏ W ∈ G, (↑(∑ i ∈ Finset.Icc 1 c, r i * i.descFactorial W.card) : ℝ)) /
        (S.card.descFactorial (unionV G).card : ℝ)) := by
  let l := ∏ i ∈ Finset.Icc 1 c, i.factorial ^ r i * (r i).factorial
  have hl : 0 < (l : ℝ) := by
    apply Nat.cast_pos.mpr
    apply Finset.prod_pos
    intro i _
    exact mul_pos (pow_pos (Nat.factorial_pos _) _) (Nat.factorial_pos _)
  have hd : 0 < (S.card.descFactorial (unionV G).card : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (Finset.card_le_card sub))
  have h := (Nat.cast_le (α := ℝ)).mpr (L44_aux3 S K c r C hC G sub hit)
  have he : multiplicity S.card c r = (S.card.factorial : ℝ) / (l : ℝ) := by
    simp only [multiplicity, l, Nat.cast_prod, Nat.cast_mul, Nat.cast_pow]
  rw [he, div_mul_div_comm, le_div_iff₀ (mul_pos hl hd), ← mul_assoc]
  simp only [l, Nat.cast_mul, Nat.cast_prod] at h ⊢
  exact h
theorem L44_aux5 (P Q : Fam n) (hp : disj P) (hq : disj Q) :
    let T := P ×ˢ Q
    let cell := fun z : Block n × Block n => z.1 ∩ z.2
    (T : Set (Block n × Block n)).PairwiseDisjoint cell ∧
    Ipair P Q = ∑ z ∈ T, d (cell z).card := by
  let T := P ×ˢ Q
  let cell := fun z : Block n × Block n => z.1 ∩ z.2
  have hd : (T : Set (Block n × Block n)).PairwiseDisjoint cell := by
    intro i hi j hj ne
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_product.mp hi
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_product.mp hj
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hxi
    obtain ⟨h₃,h₄⟩ := Finset.mem_inter.mp hxj
    apply ne
    apply Prod.ext
    · by_contra hn
      exact Finset.disjoint_left.mp (hp hi₁ hj₁ hn) h₁ h₃
    · by_contra hn
      exact Finset.disjoint_left.mp (hq hi₂ hj₂ hn) h₂ h₄
  refine ⟨hd, ?_⟩
  have he : inside P ∩ inside Q = T.biUnion (fun z => pairs (cell z)) := by
    ext U
    simp only [inside, pairs, T, cell, Finset.mem_inter, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.mem_product]
    constructor
    · rintro ⟨⟨V,hV,hUV,hc⟩,⟨W,hW,hUW,_⟩⟩
      exact ⟨(V,W), ⟨hV,hW⟩, fun _ h => Finset.mem_inter.mpr ⟨hUV h,hUW h⟩, hc⟩
    · rintro ⟨z,⟨hV,hW⟩,hs,hc⟩
      exact ⟨⟨_,hV,fun _ h => (Finset.mem_inter.mp (hs h)).1,hc⟩,
        ⟨_,hW,fun _ h => (Finset.mem_inter.mp (hs h)).2,hc⟩⟩
  have hd' : (T : Set (Block n × Block n)).PairwiseDisjoint (fun z => pairs (cell z)) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro U hUi hUj
    obtain ⟨hu,hc⟩ := Finset.mem_powersetCard.mp hUi
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    exact Finset.disjoint_left.mp (hd hi hj ne) (hu hx)
      ((Finset.mem_powersetCard.mp hUj).1 hx)
  unfold Ipair
  rw [he, Finset.card_biUnion hd', Nat.cast_sum]
  simp only [pairs, Finset.card_powersetCard, d, T, cell]
set_option maxHeartbeats 600000 in
theorem L44_aux6 (P Q : Fam n) (hp : disj P) (hq : disj Q) (c : ℕ) :
    ∃ C : Fam n, disj C ∧ (∀ W ∈ C, ∃ U ∈ P, ∃ V ∈ Q, W = U ∩ V) ∧
      Ipair P Q = (∑ W ∈ C, d W.card) ∧
      bigJ c P Q = (∑ W ∈ C, if 3*c < 4*W.card then (1 : ℝ) else 0) ∧
      cores P Q = ∑ W ∈ C, if 3*L n ≤ 2*(W.card : ℝ) then (W.card : ℝ) else 0 := by
  let T := P ×ˢ Q
  let cell := fun z : Block n × Block n => z.1 ∩ z.2
  let S := T.filter fun z => 0 < (cell z).card
  obtain ⟨hd,hi⟩ := L44_aux5 P Q hp hq
  have inj : Set.InjOn cell (S : Set (Block n × Block n)) := by
    intro i h j k eq
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp h
    obtain ⟨hj,_⟩ := Finset.mem_filter.mp k
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hc
    by_contra hn
    exact Finset.disjoint_left.mp (hd hi hj hn) hx (eq ▸ hx : x ∈ cell j)
  have sum (f : ℕ → ℝ) (h : f 0 = 0) :
      (∑ z ∈ T, f (cell z).card) = ∑ W ∈ S.image cell, f W.card := by
    rw [Finset.sum_image inj]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hz'
    have hc : (cell z).card = 0 := by
      by_contra hn
      exact hz' (Finset.mem_filter.mpr ⟨hz,Nat.pos_of_ne_zero hn⟩)
    rw [hc,h]
  refine ⟨S.image cell, ?_, ?_, hi.trans (sum d (by norm_num [d])), ?_, ?_⟩
  · intro U hU V hV ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hV
    exact hd (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
      (fun e => ne (congrArg cell e))
  · intro W hW
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    exact ⟨_,h₁,_,h₂,rfl⟩
  · unfold bigJ
    rw [L7]
    refine Eq.trans ?_ (sum (fun i => if 3*c < 4*i then 1 else 0) (by simp))
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : 3*c < 4*(z.1 ∩ z.2).card <;> simp [cell,h]
  · exact sum (fun i => if 3*L n ≤ 2*(i : ℝ) then (i : ℝ) else 0) (by simp)
theorem L44_aux7 (s : Finset (Block n)) (z : Block n → ℝ)
    (hz : ∀ W ∈ s, 0 ≤ z W) :
    (∑ G ∈ s.powerset, ∏ W ∈ G, z W) ≤ Real.exp (∑ W ∈ s, z W) := by
  rw [← Finset.prod_one_add, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro W hW
    exact add_nonneg zero_le_one (hz W hW)
  · intro W _
    rw [add_comm]
    exact Real.add_one_le_exp _
theorem L44_aux8 (S : Block n) (K c : ℕ) (r : Profile)
    (P : Fam n)
    (wt : ℕ → ℝ) (hw : ∀ i, 0 ≤ wt i)
    (H : ℝ) (C : Finset (Fam n)) (hC : C ⊆ shapes S K c r)
    (hc : ∀ Q ∈ C, cores P Q ≤ H)
    (Cells : Fam n → Fam n)
    (ht : ∀ Q ∈ C, disj (Cells Q) ∧
      (∀ W ∈ Cells Q, ∃ U ∈ P, ∃ V ∈ Q, W = U ∩ V) ∧
      cores P Q = ∑ W ∈ Cells Q,
        if 3*L n ≤ 2*(W.card : ℝ) then (W.card : ℝ) else 0) :
    let A := P.biUnion fun U => U.powerset
    let good := A.powerset.filter fun G => disj G ∧ unionV G ⊆ S ∧
      (∑ W ∈ G, if 3*L n ≤ 2*(W.card : ℝ) then (W.card : ℝ) else 0) ≤ H
    (∑ Q ∈ C, ∏ W ∈ Cells Q, (1 + wt W.card)) ≤
      multiplicity S.card c r * ∑ G ∈ good,
        (∏ W ∈ G, (↑(∑ i ∈ Finset.Icc 1 c, r i * i.descFactorial W.card) : ℝ) *
          wt W.card) / (S.card.descFactorial (unionV G).card : ℝ) := by
  intro A good
  have binsQ (Q : Fam n) (hQ : Q ∈ C) : disj Q ∧ unionV Q = S := by
    have t := hC hQ
    simp only [shapes, bins, Finset.mem_filter] at t
    exact ⟨t.1.2.1,t.1.2.2.1⟩
  have hg (Q : Fam n) (hQ : Q ∈ C) : (Cells Q).powerset ⊆ good := by
    intro G hG
    have hs := Finset.mem_powerset.mp hG
    obtain ⟨hd,hcell,he⟩ := ht Q hQ
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_⟩
    · intro W hW
      obtain ⟨U,hU,V,_,e⟩ := hcell W (hs hW)
      exact Finset.mem_biUnion.mpr ⟨U,hU,Finset.mem_powerset.mpr (by rw [e]; exact Finset.inter_subset_left)⟩
    · exact fun _ hi _ hj ne => hd (hs hi) (hs hj) ne
    · intro x hx
      obtain ⟨W,hW,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨U,_,V,hV,rfl⟩ := hcell W (hs hW)
      rw [← (binsQ Q hQ).2]
      exact Finset.mem_biUnion.mpr ⟨V,hV,(Finset.mem_inter.mp hx).2⟩
    · refine le_trans ?_ (he ▸ hc Q hQ : (∑ W ∈ Cells Q,
        if 3*L n ≤ 2*(W.card : ℝ) then (W.card : ℝ) else 0) ≤ H)
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro W _ _
      split <;> positivity
  have each (Q : Fam n) (hQ : Q ∈ C) :
      (∏ W ∈ Cells Q, (1 + wt W.card)) = ∑ G ∈ good,
        if G ⊆ Cells Q then ∏ W ∈ G, wt W.card else 0 := by
    rw [Finset.prod_one_add, ← Finset.sum_filter]
    have eq : good.filter (fun G => G ⊆ Cells Q) = (Cells Q).powerset := by
      ext G
      exact ⟨fun h => Finset.mem_powerset.mpr (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨hg Q hQ h,Finset.mem_powerset.mp h⟩⟩
    rw [eq]
  rw [Finset.sum_congr rfl each, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro G hG
  have hsub := (Finset.mem_filter.mp hG).2.2.1
  let D := C.filter fun Q => G ⊆ Cells Q
  have hs : D ⊆ shapes S K c r := fun _ h => hC (Finset.mem_filter.mp h).1
  have hit : ∀ Q ∈ D, ∀ W ∈ G, ∃ V ∈ Q, W ⊆ V := by
    intro Q hQ W hW
    obtain ⟨hQ,hg'⟩ := Finset.mem_filter.mp hQ
    obtain ⟨_,_,V,hV,rfl⟩ := (ht Q hQ).2.1 W (hg' hW)
    exact ⟨V,hV,Finset.inter_subset_right⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.prod_mul_distrib]
  refine (mul_le_mul_of_nonneg_right (L44_aux4 S K c r D hs G hsub hit)
    (Finset.prod_nonneg (fun W _ => hw W.card))).trans ?_
  exact le_of_eq (by ring)
theorem L44_aux9 (S : Block n) (c : ℕ) (r : Profile) :
    0 ≤ multiplicity S.card c r := by
  unfold multiplicity
  exact div_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => by positivity)
theorem L44_aux10 (S : Block n) (K c : ℕ) (r : Profile)
    (C : Finset (Fam n)) (hC : C ⊆ shapes S K c r) :
    (C.card : ℝ) ≤ multiplicity S.card c r := by
  have h := L44_aux4 S K c r C hC ∅ (by simp [unionV]) (by simp)
  simpa [unionV] using h
theorem L44_aux11 (A : Fam n) (good : Finset (Fam n))
    (sub : good ⊆ A.powerset)
    (F : Fam n → ℝ) (B : ℝ)
    (cover : ∃ (m : ℕ) (u : ℕ → ℝ) (z : ℕ → Block n → ℝ),
      (∀ i < m, 0 ≤ u i ∧ ∀ W ∈ A, 0 ≤ z i W) ∧
      (∀ G ∈ good, F G ≤ ∑ i ∈ Finset.range m, u i * ∏ W ∈ G, z i W) ∧
      (∑ i ∈ Finset.range m, u i * Real.exp (∑ W ∈ A, z i W)) ≤ B) :
    (∑ G ∈ good, F G) ≤ B := by
  obtain ⟨m,u,z,hz,hF,hb⟩ := cover
  refine (Finset.sum_le_sum hF).trans (le_trans ?_ hb)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hu,hz⟩ := hz i (Finset.mem_range.mp hi)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hu
  refine le_trans ?_ (L44_aux7 A (z i) hz)
  apply Finset.sum_le_sum_of_subset_of_nonneg sub
  intro G hG _
  exact Finset.prod_nonneg fun W hW => hz W (Finset.mem_powerset.mp hG hW)
set_option maxHeartbeats 800000 in
theorem L44_aux12 (S : Block n) (K c : ℕ) (r : Profile)
    (P : Fam n) (hp : disj P) (C : Finset (Fam n)) (hC : C ⊆ shapes S K c r)
    (τ σ H D B : ℝ) (ht : 0 ≤ τ) (hs : 0 ≤ σ)
    (hc : ∀ Q ∈ C, cores P Q ≤ H)
    (cover : let A := P.biUnion fun U => U.powerset
      let w := fun i : ℕ => Real.exp ((Real.log 2 + τ) * d i +
        σ * (if 3*c < 4*i then 1 else 0)) - 1
      ∃ (l : ℕ) (u : ℕ → ℝ) (z : ℕ → Block n → ℝ),
        (∀ i < l, 0 ≤ u i ∧ ∀ W ∈ A, 0 ≤ z i W) ∧
        (∀ G ∈ A.powerset, disj G → unionV G ⊆ S →
          (∑ W ∈ G, if 3*L n ≤ 2*(W.card : ℝ) then (W.card : ℝ) else 0) ≤ H →
          (∏ W ∈ G, (↑(∑ i ∈ Finset.Icc 1 c, r i * i.descFactorial W.card) : ℝ) *
            w W.card) / (S.card.descFactorial (unionV G).card : ℝ) ≤
            ∑ i ∈ Finset.range l, u i * ∏ W ∈ G, z i W) ∧
        (∑ i ∈ Finset.range l, u i * Real.exp (∑ W ∈ A, z i W)) ≤ B * Real.exp D) :
    (∑ Q ∈ C, Real.exp ((Real.log 2 + τ) * Ipair P Q + σ * bigJ c P Q - D))
      ≤ multiplicity S.card c r * B := by
  let A := P.biUnion fun U => U.powerset
  let w := fun i : ℕ => Real.exp ((Real.log 2 + τ) * d i +
    σ * (if 3*c < 4*i then 1 else 0)) - 1
  have hw (i : ℕ) : 0 ≤ w i := by
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    unfold w d
    apply sub_nonneg.mpr
    rw [← Real.exp_zero, Real.exp_le_exp]
    split <;> positivity
  have hall (Q : Fam n) (hQ : Q ∈ C) := L44_aux6 P Q hp (by
    have t := hC hQ
    simp only [shapes, bins, Finset.mem_filter] at t
    exact t.1.2.1) c
  choose! cells hcells using hall
  have g (Q : Fam n) (hQ : Q ∈ C) :
      Real.exp ((Real.log 2 + τ) * Ipair P Q + σ * bigJ c P Q - D) =
      (∏ W ∈ cells Q, (1 + w W.card)) / Real.exp D := by
    obtain ⟨_,_,hi,hj,_⟩ := hcells Q hQ
    rw [Real.exp_sub, hi, hj, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Real.exp_sum]
    simp only [w, add_comm (1 : ℝ), sub_add_cancel]
  rw [Finset.sum_congr rfl g, ← Finset.sum_div, div_le_iff₀ (Real.exp_pos _), mul_assoc]
  refine (L44_aux8 S K c r P w hw H C hC hc cells ?_).trans ?_
  · intro Q hQ
    obtain ⟨hd,hh,_,_,he⟩ := hcells Q hQ
    exact ⟨hd,hh,he⟩
  apply mul_le_mul_of_nonneg_left _ (L44_aux9 S c r)
  apply L44_aux11 A _ (Finset.filter_subset _ _)
  obtain ⟨l,u,z,hz,hcost,hb⟩ := cover
  refine ⟨l,u,z,hz,?_,hb⟩
  intro G hG
  obtain ⟨hG,hd,hsub,hh⟩ := Finset.mem_filter.mp hG
  exact hcost G hG hd hsub hh
theorem L44_aux13 (D : Finset (Fam n)) (K c : ℕ) (r : Profile)
    (ok : Fam n → Prop) (R : Fam n → Prop) [DecidablePred R] (f : Fam n → ℝ) (B : ℝ)
    (hb : ∀ V ∈ D, ∀ C : Finset (Fam n), C ⊆ shapes (leftV V) K c r →
      (∀ Q ∈ C, R Q) → (∑ Q ∈ C, f Q) ≤ B) :
    (∑ t ∈ tokens D K c r ok with R t.2, f t.2) ≤ (D.card : ℝ) * B := by
  let T := (tokens D K c r ok).filter fun t => R t.2
  have mem (t : Item n) (ht : t ∈ T) :
      t.1 ∈ D ∧ t.2 ∈ shapes (leftV t.1) K c r ∧ R t.2 := by
    simp only [T, tokens, Finset.mem_filter] at ht
    exact ⟨ht.1.2.1,ht.1.2.2.1,ht.2⟩
  have hm : ∀ t ∈ T, t.1 ∈ D := fun t ht => (mem t ht).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hm (fun t => f t.2),
    ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro V hV
  let L := T.filter fun t => t.1 = V
  have inj : Set.InjOn Prod.snd (L : Set (Item n)) := by
    intro a ha b hb h
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h
  rw [← Finset.sum_image (f := f) inj]
  apply hb V hV
  · intro Q hQ
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨ht,hv⟩ := Finset.mem_filter.mp ht
    rw [← hv]
    exact (mem t ht).2.1
  · intro Q hQ
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hQ
    exact (mem t (Finset.mem_filter.mp ht).1).2.2
theorem L44_aux14 (D : Finset (Fam n)) (M K c : ℕ) (r : Profile)
    (ok : Fam n → Prop) (a τ σ H Z B : ℝ)
    (hD : ∀ V ∈ D, (leftV V).card = M)
    (ha : 0 ≤ a) (hb : 0 ≤ B)
    (cost : ∀ P : Fam n, disj P → (∃ V ∈ D, P ∈ shapes (leftV V) K c r) →
      ∀ V ∈ D, ∀ C : Finset (Fam n), C ⊆ shapes (leftV V) K c r →
      (∀ Q ∈ C, cores P Q ≤ H) →
      (∑ Q ∈ C, Real.exp ((Real.log 2 + τ) * Ipair P Q + σ * bigJ c P Q - Z)) ≤
        multiplicity M c r * B) :
    let C := tokens D K c r ok
    (∑ i ∈ C, ∑ j ∈ C with ¬ H < cores i.2 j.2,
      a * a * Real.exp ((Real.log 2 + τ) * Ipair i.2 j.2 + σ * bigJ c i.2 j.2 - Z))
      ≤ B * ((D.card : ℝ) * multiplicity M c r * a)^2 := by
  intro C
  have count : (C.card : ℝ) ≤ (D.card : ℝ) * multiplicity M c r := by
    have h := L44_aux13 D K c r ok (fun _ => True) (fun _ => 1)
      (multiplicity M c r) (by
        intro V hV T hT _
        simpa [hD V hV] using L44_aux10 (leftV V) K c r T hT)
    simpa [C] using h
  have row (i : Item n) (hi : i ∈ C) :
      (∑ j ∈ C with ¬ H < cores i.2 j.2, a * a *
          Real.exp ((Real.log 2 + τ) * Ipair i.2 j.2 + σ * bigJ c i.2 j.2 - Z)) ≤
        a * a * (D.card * (multiplicity M c r * B)) := by
    simp only [C, tokens, Finset.mem_filter] at hi
    have hp : disj i.2 := by
      have t := hi.2.2.1
      simp only [shapes, bins, Finset.mem_filter] at t
      exact t.1.2.1
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha ha)
    refine L44_aux13 D K c r ok (fun Q => ¬ H < cores i.2 Q)
      (fun Q => Real.exp ((Real.log 2 + τ) * Ipair i.2 Q + σ * bigJ c i.2 Q - Z))
      _ ?_
    intro V hV T hT h
    exact cost i.2 hp ⟨i.1,hi.2.1,hi.2.2.1⟩ V hV T hT (fun Q hQ => le_of_not_gt (h Q hQ))
  have ht : 0 ≤ multiplicity M c r := by
    unfold multiplicity
    exact div_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => by positivity)
  refine (Finset.sum_le_sum row).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right count (by positivity)).trans ?_
  exact le_of_eq (by ring)
theorem L44_aux15 (u : ThinSetup n A k H j r) :
    ∀ V ∈ matchings H j, (leftV V).card = n - A*j := by
  intro V hV
  obtain ⟨hVH,he,hd⟩ := Finset.mem_filter.mp hV
  have size : (unionV V).card = A*j := by
    unfold unionV
    rw [Finset.card_biUnion (show (V : Set (Block n)).PairwiseDisjoint id from hd)]
    have same : ∀ U ∈ V, (id U).card = A := fun U hU =>
      (u.ht.1.2.1 U (Finset.mem_powerset.mp hVH hU)).1
    rw [Finset.sum_congr rfl same, Finset.sum_const, he, nsmul_eq_mul, Nat.cast_id, mul_comm]
  unfold leftV
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), size, Finset.card_univ,
    Fintype.card_fin]
set_option maxHeartbeats 1500000 in
theorem L44_aux16 (u : ThinSetup n A k H j r)
    (cover :
      let c := A-1
      let M := n-A*j
      let f := edgesIn c r
      let q := (r c : ℝ) / nu (leftV H).card c
      let τ := 2*f/d n
      let σ := 2*q + 2*n/pwr c
      let D := f^2/d n + (r c : ℝ)^2/nu M c
      let Hmax := (1-Real.exp (-1000000))*M
      ∀ P : Fam n, disj P → (∃ T ∈ matchings H j, P ∈ shapes (leftV T) (k-j) c r) →
      ∀ V ∈ matchings H j,
          let rows := P.biUnion fun U => U.powerset
          let w := fun i : ℕ => Real.exp ((Real.log 2 + τ) * d i +
            σ * (if 3*c < 4*i then 1 else 0)) - 1
          ∃ (l : ℕ) (u : ℕ → ℝ) (z : ℕ → Block n → ℝ),
            (∀ i < l, 0 ≤ u i ∧ ∀ W ∈ rows, 0 ≤ z i W) ∧
            (∀ G ∈ rows.powerset, disj G → unionV G ⊆ leftV V →
              (∑ W ∈ G, if 3*L n ≤ 2*(W.card : ℝ) then (W.card : ℝ) else 0) ≤ Hmax →
              (∏ W ∈ G, (↑(∑ i ∈ Finset.Icc 1 c, r i * i.descFactorial W.card) : ℝ) *
                w W.card) / ((leftV V).card.descFactorial (unionV G).card : ℝ) ≤
                ∑ i ∈ Finset.range l, u i * ∏ W ∈ G, z i W) ∧
            (∑ i ∈ Finset.range l, u i * Real.exp (∑ W ∈ rows, z i W)) ≤ (1 + eps n) * Real.exp D) :
    (sparseTrial A k H j r).FarSum := by
  let c := A-1
  let M := n-A*j
  let f := edgesIn c r
  let q := (r c : ℝ) / nu (leftV H).card c
  let τ := 2*f/d n
  let σ := 2*q + 2*n/pwr c
  let D := f^2/d n + (r c : ℝ)^2/nu M c
  let Hmax := (1-Real.exp (-1000000))*M
  let a := Real.exp (-f*Real.log 2 - f^2/(2*d n) -
    ((r c : ℝ)^2/nu M c)/2 - (r c : ℝ)*n/pwr c)
  have ht : 0 ≤ τ := by
    have hf : 0 ≤ f := Finset.sum_nonneg fun i _ => by unfold d; positivity
    unfold τ d
    positivity
  have hs : 0 ≤ σ := by unfold σ q nu pwr; positivity
  have hb : 0 ≤ 1 + eps n := by unfold eps; linarith only [L11 n]
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hv := L44_aux15 u
  have h := L44_aux14 (matchings H j) M (k-j) c r (admissS H) a τ σ Hmax D
    (1 + eps n) hv ha hb (by
      intro P hp hP V hV C hC hc
      have t := L44_aux12 (leftV V) (k-j) c r P hp C hC τ σ Hmax D
        (1 + eps n) ht hs hc (cover P hp hP V hV)
      rw [hv V hV] at t
      exact t)
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  change a * a * Real.exp (Ipair i.2 t.2 * Real.log 2 - f^2/d n -
    (r c : ℝ)^2/nu M c + 2*f*Ipair i.2 t.2/d n +
    2*q*bigJ c i.2 t.2 + 2*bigJ c i.2 t.2*n/pwr c) = _
  unfold τ σ D
  congr 2
  ring
theorem L44_aux17 :
    Real.log (695/1000) ≤ -(3635/10000) := by
  have h := Real.log_nonpos
    (show (0 : ℝ) ≤ (695/1000)^61 * 2^32 by positivity)
    (show (695/1000 : ℝ)^61 * 2^32 ≤ 1 by norm_num)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_two_gt_d9]
theorem L44_aux18 (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 305/1000) :
    (1-p) * Real.log (1-p) + Real.log 2 / 2 * (2386/1000) * p ≤ -p/1000 := by
  let q := p / (305/1000)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : 0 ≤ 1-q := by unfold q; linarith
  have h := Real.convexOn_mul_log.2 (show (695/1000 : ℝ) ∈ Set.Ici 0 by
    exact Set.mem_Ici.mpr (by norm_num)) (show (1 : ℝ) ∈ Set.Ici 0 by
    exact Set.mem_Ici.mpr zero_le_one) hq hq' (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at h
  rw [show q * (695/1000) + (1-q)*1 = 1-p by unfold q; ring] at h
  unfold q at h
  linarith only [h, mul_le_mul_of_nonneg_left L44_aux17 hp,
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hp, hp]
theorem L44_aux19 (t E : ℝ) (ht : E ≤ t) (he : 0 < E) (hu : t ≤ 695/1000) :
    t * Real.log t + t * (361/1000 - Real.log t) / 2 ≤ -E/1000 := by
  have h := (Real.log_le_log (he.trans_le ht) hu).trans L44_aux17
  linarith only [mul_le_mul_of_nonneg_left h (he.le.trans ht), ht, he]
theorem L44_aux20 {K c : ℕ}
    (P : Fam n) (S : Block n) (hp : P ∈ shapes S K c r) (f : ℕ → ℝ) :
    (∑ W ∈ P, f W.card) = ∑ i ∈ Finset.Icc 1 c, (r i : ℝ) * f i := by
  simp only [shapes, bins, Finset.mem_filter] at hp
  have hs : ∀ W ∈ P, W.card ∈ Finset.Icc 1 c :=
    fun W hW => Finset.mem_Icc.mpr (hp.1.2.2.2.2 W hW)
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hs
    (fun W : Block n => f W.card)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hp.2 i hi, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro W hW
  rw [(Finset.mem_filter.mp hW).2]
set_option maxHeartbeats 500000 in
theorem L44_aux21 {M K c : ℕ} (h : Rounded n M K c r)
    (hg : SubGaussian M K c) (hz : Saddle M K c (zeta M K c))
    (P : Fam n) (S : Block n) (hp : P ∈ shapes S K c r) :
    let m := (M : ℝ)/K
    let a := Real.log 2
    (∑ W ∈ P, Real.exp (a * (m - W.card))) ≤
      K * Real.exp (3*a^2/4) + (L n)^4 * Real.exp (a * (10 * Real.sqrt (L n))) := by
  intro m a
  let p := distSize c (zeta M K c)
  let f := fun i : ℕ => Real.exp (a * (m - i))
  let B := Real.exp (a * (10 * Real.sqrt (L n)))
  have ha : 0 ≤ a := Real.log_nonneg (by norm_num)
  have hw (i : ℕ) : 0 ≤ wt (zeta M K c) i := by
    have hpos := hz.1
    unfold wt
    positivity
  have hpos : 0 ≤ Hpoly c (zeta M K c) := Finset.sum_nonneg (fun i _ => hw i)
  have hp0 (i : ℕ) : 0 ≤ p i := div_nonneg (hw i) hpos
  have hb : 0 ≤ B := (Real.exp_pos _).le
  have hx : (∑ i ∈ Finset.Icc 1 c, p i * f i) ≤ Real.exp (3*a^2/4) := by
    refine le_trans ?_ (le_of_eq (show Real.exp (3*(-a)^2/4) = _ by ring_nf))
    refine le_trans (le_of_eq ?_) (hg (-a))
    apply Finset.sum_congr rfl
    intro i _
    change p i * Real.exp (a * (m-i)) = p i * Real.exp (-a * ((i : ℝ)-m))
    rw [show -a * ((i : ℝ)-m) = a * (m-i) by ring]
  have pt (i : ℕ) (hi : i ∈ Finset.Icc 1 c) :
      (r i : ℝ) * f i ≤ K * (p i * f i) + |(r i : ℝ)-K*p i| * B := by
    by_cases hn : r i = 0
    · rw [hn, Nat.cast_zero, zero_mul]
      have hf : 0 ≤ f i := (Real.exp_pos _).le
      have hpi := hp0 i
      positivity
    have he := (abs_le.mp (h.2.2.1 i hi (Nat.pos_of_ne_zero hn))).1
    have hle : f i ≤ B := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by unfold m; linarith only [he]) ha)
    have hval := mul_le_mul (le_abs_self ((r i : ℝ)-K*p i)) hle
      (Real.exp_pos _).le (abs_nonneg _)
    linarith only [hval]
  change (∑ W ∈ P, f W.card) ≤ _
  rw [L44_aux20 P S hp f]
  refine (Finset.sum_le_sum pt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right h.2.2.2.2 hb)
theorem L44_aux22 {M K c : ℕ} (P F : Fam n) (S : Block n)
    (hp : P ∈ shapes S K c r) (hM : S.card = M) (hK : 0 < K) (hs : F ⊆ P)
    (a b t : ℝ) (ht : 0 < t)
    (hg : (∑ W ∈ P, Real.exp (a * ((M : ℝ)/K - W.card))) ≤ K * Real.exp b) :
    (∑ W ∈ F, a * ((W.card : ℝ) - (M : ℝ)/K)) ≤
      ((K : ℝ) - F.card) * (b - Real.log t - 1) + K * t := by
  let y := fun W : Block n => a * ((M : ℝ)/K - W.card)
  let z := b - Real.log t
  simp only [shapes, bins, Finset.mem_filter] at hp
  have hd : disj P := hp.1.2.1
  have hsum : (∑ W ∈ P, (W.card : ℝ)) = M := by
    have e : (∑ W ∈ P, W.card) = M := by
      have hh : (unionV P).card = M := by rw [hp.1.2.2.1,hM]
      unfold unionV at hh
      rw [Finset.card_biUnion (show (P : Set (Block n)).PairwiseDisjoint id from hd)] at hh
      exact hh
    rw [← Nat.cast_sum, e]
  have hk : P.card = K := hp.1.2.2.2.1
  have tot : (∑ W ∈ P, y W) = 0 := by
    unfold y
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hk, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_pos.mpr hK : (0 : ℝ) < K).ne', hsum, sub_self, mul_zero]
  have eq : (∑ W ∈ F, a * ((W.card : ℝ) - (M : ℝ)/K)) = ∑ W ∈ P \ F, y W := by
    rw [Finset.sum_sdiff_eq_sub hs, tot, zero_sub, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro W _
    unfold y
    ring
  rw [eq]
  have part : (∑ W ∈ P \ F, Real.exp (y W)) ≤ K * Real.exp b :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset)
      (fun _ _ _ => (Real.exp_pos _).le)) hg
  have point (W : Block n) (_ : W ∈ P \ F) :
      y W ≤ z-1 + Real.exp (y W) / Real.exp z := by
    rw [← Real.exp_sub]
    linarith only [Real.add_one_le_exp (y W-z)]
  refine (Finset.sum_le_sum point).trans ?_
  have hFK : F.card ≤ K := hk ▸ Finset.card_le_card hs
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_sdiff_of_subset hs, hk,
      nsmul_eq_mul, Nat.cast_sub hFK, ← Finset.sum_div]
  apply add_le_add le_rfl
  refine (div_le_div_of_nonneg_right part (Real.exp_pos _).le).trans ?_
  unfold z
  rw [Real.exp_sub, Real.exp_log ht]
  have := Real.exp_pos b
  exact le_of_eq (by field_simp)
theorem L44_aux23 (M x : ℝ) (hm : 0 < M) (hx : 1 ≤ x) :
    (x-1)*Real.log (x/M) ≤ 1+(x-1)*Real.log ((x-1)/M) := by
  rcases hx.eq_or_lt with e|h
  · rw [← e]
    norm_num
  have ha : 0 < x-1 := by linarith
  have hr : 0 < x := by linarith
  have t := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos hr ha)) ha.le
  rw [Real.log_div hr.ne' ha.ne', sub_mul (x/(x-1)), div_mul_cancel₀ _ ha.ne'] at t
  rw [Real.log_div hr.ne' hm.ne', Real.log_div ha.ne' hm.ne']
  linarith only [t]
theorem L44_aux24 (M s : ℕ) (hm : 0 < (M : ℝ)) (hs : s ≤ M) :
    Real.log ((M : ℝ)^s / (M.descFactorial s : ℝ)) ≤
      s + ((M : ℝ)-s)*Real.log (((M : ℝ)-s)/M) := by
  induction s with
  | zero => simp [Nat.descFactorial_zero, hm.ne']
  | succ s ih =>
    have le : s ≤ M := by omega
    have hpos : 0 < (M.descFactorial s : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr le)
    have hlt : 1 ≤ (M : ℝ) - s := by
      have : (s : ℝ) + 1 ≤ M := by exact_mod_cast hs
      linarith
    have hx : 0 < (M : ℝ) - s := by linarith
    have hb := L44_aux23 M ((M : ℝ)-s) hm hlt
    have hi := ih le
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub le, Nat.cast_succ,
      show (M : ℝ)-(s+1) = M-s-1 by ring,
      Real.log_div (by positivity) (mul_pos hx hpos).ne', Real.log_mul hx.ne' hpos.ne',
      Real.log_pow, Nat.cast_succ]
    rw [Real.log_div (by positivity) hpos.ne', Real.log_pow] at hi
    rw [Real.log_div hx.ne' hm.ne'] at hb hi
    linarith only [hi,hb]
theorem L44_aux25 (M s y : ℝ) (hm : 0 < M) (hy : y ≤ s) (hs : s ≤ M)
    (_h : y < M) :
    s+(M-s)*Real.log ((M-s)/M) ≤
      y+(M-y)*Real.log ((M-y)/M) + (1-Real.log ((M-y)/M))*(s-y) := by
  rcases hs.eq_or_lt with he|hl
  · rw [he]
    exact le_of_eq (by ring)
  have hx : 0 < M-s := by linarith
  have hh := Real.log_le_log (div_pos hx hm)
    (div_le_div_of_nonneg_right (show M-s ≤ M-y by linarith) hm.le)
  linarith only [mul_le_mul_of_nonneg_left hh hx.le]
theorem L44_aux26 (M s : ℝ) (hm : 0 < M) (hs : s ≤ M) :
    s+(M-s)*Real.log ((M-s)/M) ≤ s^2/M := by
  rcases hs.eq_or_lt with he|hl
  · rw [he]
    exact le_of_eq (by field_simp; ring)
  have hx : 0 < M-s := by linarith
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hm)) hx.le
  refine le_trans (add_le_add le_rfl h) (le_of_eq ?_)
  field_simp
  ring
set_option maxHeartbeats 600000 in
theorem L44_aux27 (M s : ℕ) (D y F T R : ℝ) (hm : 0 < (M : ℝ))
    (hs : s ≤ M) (hy : 0 ≤ y) (hle : y ≤ s) (hyM : y < M)
    (hR : -1000000 ≤ Real.log (((M : ℝ)-y)/M))
    (h0 : (s : ℝ) ≤ R → (s : ℝ)^2/M ≤ D)
    (hcore : (M : ℝ)/2000000 ≤ y →
      y + (M-y)*Real.log (((M : ℝ)-y)/M) + T ≤ F) :
    let X := Real.log ((M : ℝ)^s / (M.descFactorial s : ℝ))
    X ≤ D ∨ X ≤ -R/1000000 + (3/1000000)*(s : ℝ) ∨
      X ≤ -(M : ℝ)/1000000 + 5*((s : ℝ)-y) ∨
      X ≤ F + 1000001*((s : ℝ)-y) - T := by
  intro X
  have hs' : (s : ℝ) ≤ M := by exact_mod_cast hs
  have h₁ := (L44_aux24 M s hm hs).trans (L44_aux26 M s hm hs')
  by_cases h : (s : ℝ) ≤ R
  · exact Or.inl (h₁.trans (h0 h))
  right
  by_cases h' : (s : ℝ) ≤ M/1000000
  · left
    refine h₁.trans ((div_le_iff₀ hm).mpr ?_)
    have ha := mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) s)
    have hb := mul_le_mul_of_nonneg_right (le_of_not_ge h) hm.le
    linarith only [ha,hb,mul_nonneg hm.le (Nat.cast_nonneg (α := ℝ) s)]
  right
  have h₂ := (L44_aux24 M s hm hs).trans (L44_aux25 M s y hm hle hs' hyM)
  by_cases hc : (M : ℝ)/2000000 ≤ y
  · right
    have h₃ := mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr hle)
    linarith only [h₂,h₃,hcore hc]
  left
  have hn : 0 < ((M : ℝ)-y)/M := div_pos (by linarith) hm
  have ha : (2 : ℝ)⁻¹ ≤ ((M : ℝ)-y)/M :=
    (le_div_iff₀ hm).mpr (by linarith)
  have hb := Real.log_le_log (by norm_num) ha
  rw [Real.log_inv] at hb
  have hg : -1 ≤ Real.log (((M : ℝ)-y)/M) := by linarith only [hb, Real.log_two_lt_d9]
  have hu := Real.log_nonpos hn.le ((div_le_iff₀ hm).mpr (by linarith))
  have hv := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hyM.le)
  have hw := mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hle)
  linarith only [h₂,hv,hw,h',hc]
theorem L44_aux28 (M : ℕ) (G : Fam n) (hg : disj G) (hm : 0 < (M : ℝ))
    (hle : (unionV G).card ≤ M) (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i)
    (u : ℝ) (t : ℕ → ℝ)
    (h : Real.log ((M : ℝ)^(unionV G).card /
      (M.descFactorial (unionV G).card : ℝ)) ≤ u + ∑ W ∈ G, t W.card) :
    (∏ W ∈ G, v W.card) / (M.descFactorial (unionV G).card : ℝ) ≤
      Real.exp u * ∏ W ∈ G, (v W.card / (M : ℝ)^W.card * Real.exp (t W.card)) := by
  have hd : 0 < (M.descFactorial (unionV G).card : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hle)
  have hp : 0 < (M : ℝ)^(unionV G).card := by positivity
  have e := (Real.log_le_iff_le_exp (div_pos hp hd)).mp h
  have sum : (unionV G).card = ∑ W ∈ G, W.card :=
    Finset.card_biUnion (show (G : Set (Block n)).PairwiseDisjoint id from hg)
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      ← sum, ← Real.exp_sum]
  have h0 : 0 ≤ (∏ W ∈ G, v W.card) / (M : ℝ)^(unionV G).card :=
    div_nonneg (Finset.prod_nonneg fun W _ => hv _) hp.le
  rw [Real.exp_add] at e
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left e h0).trans (le_of_eq (by ring)))
  exact le_of_eq (by field_simp)
theorem L44_aux29 (v : ℕ → ℝ) (A : Fam n) (hv : ∀ i, 0 ≤ v i)
    (M : ℕ) (hm : 0 < (M : ℝ)) (H B : ℝ)
    (u : ℕ → ℝ) (t : ℕ → ℕ → ℝ)
    (budget : (∑ i ∈ Finset.range 4, Real.exp (u i + ∑ W ∈ A,
      v W.card / (M : ℝ)^W.card * Real.exp (t i W.card))) ≤ B)
    (mass : ∀ G ∈ A.powerset, disj G → (unionV G).card ≤ M →
      (∑ W ∈ G, if 3*L n ≤ 2*(W.card : ℝ) then (W.card : ℝ) else 0) ≤ H →
      ∃ i < 4, Real.log ((M : ℝ)^(unionV G).card /
        (M.descFactorial (unionV G).card : ℝ)) ≤ u i + ∑ W ∈ G, t i W.card) :
    ∃ (l : ℕ) (w : ℕ → ℝ) (z : ℕ → Block n → ℝ),
      (∀ i < l, 0 ≤ w i ∧ ∀ W ∈ A, 0 ≤ z i W) ∧
      (∀ G ∈ A.powerset, disj G → (unionV G).card ≤ M →
        (∑ W ∈ G, if 3*L n ≤ 2*(W.card : ℝ) then (W.card : ℝ) else 0) ≤ H →
        (∏ W ∈ G, v W.card) / (M.descFactorial (unionV G).card : ℝ) ≤
          ∑ i ∈ Finset.range l, w i * ∏ W ∈ G, z i W) ∧
      (∑ i ∈ Finset.range l, w i * Real.exp (∑ W ∈ A, z i W)) ≤ B := by
  let z := fun i (W : Block n) => v W.card / (M : ℝ)^W.card * Real.exp (t i W.card)
  have hz (i : ℕ) (W : Block n) : 0 ≤ z i W := by
    unfold z
    have := hv W.card
    positivity
  refine ⟨4,fun i => Real.exp (u i),z,fun i _ => ⟨(Real.exp_pos _).le,fun W _ => hz i W⟩,?_,?_⟩
  · intro G hG hg hle hh
    obtain ⟨i,hi,he⟩ := mass G hG hg hle hh
    refine (L44_aux28 M G hg hm hle v hv (u i) (t i) he).trans ?_
    exact Finset.single_le_sum
      (f := fun l => Real.exp (u l) * ∏ W ∈ G, z l W)
      (fun l _ => mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun W _ => hz l W))
      (Finset.mem_range.mpr hi)
  · simpa only [Real.exp_add, z] using budget
set_option maxHeartbeats 600000 in
theorem L44_aux30 (M : ℕ) (hm : 0 < (M : ℝ)) (G : Fam n)
    (hg : disj G) (hle : (unionV G).card ≤ M) (D F R : ℝ) (T : ℕ → ℝ)
    (h0 : R^2/(M : ℝ) ≤ D)
    (u : ℕ → ℝ) (t : ℕ → ℕ → ℝ)
    (hu : u 0 = D ∧ u 1 = -R/1000000 ∧ u 2 = -(M : ℝ)/1000000 ∧ u 3 = F)
    (ht : ∀ j, t 0 j = 0 ∧ t 1 j = 3/1000000 * (j : ℝ) ∧
      t 2 j = (if 3*L n ≤ 2*(j : ℝ) then 0 else 5*(j : ℝ)) ∧
      t 3 j = (if 3*L n ≤ 2*(j : ℝ) then -T j else 1000001*(j : ℝ)))
    (hc : (∑ W ∈ G, if 3*L n ≤ 2*(W.card : ℝ) then (W.card : ℝ) else 0) ≤
      (1-Real.exp (-1000000))*M)
    (hcore :
      let y := ∑ W ∈ G, if 3*L n ≤ 2*(W.card : ℝ) then (W.card : ℝ) else 0
      (M : ℝ)/2000000 ≤ y →
        y+((M : ℝ)-y)*Real.log (((M : ℝ)-y)/M) +
          (∑ W ∈ G, if 3*L n ≤ 2*(W.card : ℝ) then T W.card else 0) ≤ F) :
    ∃ i < 4, Real.log ((M : ℝ)^(unionV G).card /
        (M.descFactorial (unionV G).card : ℝ)) ≤ u i + ∑ W ∈ G, t i W.card := by
  let s := (unionV G).card
  let large := fun W : Block n => 3*L n ≤ 2*(W.card : ℝ)
  let y := ∑ W ∈ G, if large W then (W.card : ℝ) else 0
  let Z := ∑ W ∈ G, if large W then T W.card else 0
  have sum : (s : ℝ) = ∑ W ∈ G, (W.card : ℝ) := by
    have hs : s = ∑ W ∈ G, W.card :=
      Finset.card_biUnion (show (G : Set (Block n)).PairwiseDisjoint id from hg)
    rw [hs,Nat.cast_sum]
  have y0 : 0 ≤ y := Finset.sum_nonneg fun W _ => by split <;> positivity
  have ys : y ≤ s := by
    rw [sum]
    apply Finset.sum_le_sum
    intro W _
    split <;> simp
  have ep := Real.exp_pos (-1000000)
  have e : Real.exp (-1000000) ≤ ((M : ℝ)-y)/M := by
    apply (le_div_iff₀ hm).mpr
    change y ≤ _ at hc
    linarith only [hc]
  have yM : y < M := by
    have he := (le_div_iff₀ hm).mp e
    linarith only [he,mul_pos ep hm]
  have el := Real.log_le_log ep e
  rw [Real.log_exp] at el
  have hR (hs : (s : ℝ) ≤ R) : (s : ℝ)^2 / M ≤ D := by
    have hs0 := Nat.cast_nonneg (α := ℝ) s
    refine le_trans (div_le_div_of_nonneg_right ?_ hm.le) h0
    rw [sq, sq]
    exact mul_le_mul hs hs hs0 (hs0.trans hs)
  have hx := L44_aux27 M s D y F Z R hm hle y0 ys yM el hR hcore
  rcases hx with h|h|h|h
  · refine ⟨0,by decide,?_⟩
    rw [hu.1, Finset.sum_eq_zero (fun W _ => (ht W.card).1), add_zero]
    exact h
  · refine ⟨1,by decide,?_⟩
    rw [hu.2.1, Finset.sum_congr rfl (fun W _ => (ht W.card).2.1), ← Finset.mul_sum, ← sum]
    exact h
  · have eq : (∑ W ∈ G, t 2 W.card) = 5*((s : ℝ)-y) := by
      rw [sum]
      unfold y
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro W _
      rw [(ht _).2.2.1]
      unfold large
      split <;> ring
    exact ⟨2,by decide,by rw [hu.2.2.1,eq]; exact h⟩
  · have eq : (∑ W ∈ G, t 3 W.card) = 1000001*((s : ℝ)-y)-Z := by
      rw [sum]
      unfold y Z
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro W _
      rw [(ht _).2.2.2]
      unfold large
      split <;> ring
    exact ⟨3,by decide,by rw [hu.2.2.2,eq]; exact h.trans (le_of_eq (by ring))⟩
theorem L44_aux31 (P : Fam n) (h : disj P) (g : ℕ → ℝ) (hz : g 0 = 0) :
    (∑ W ∈ P.biUnion (fun U => U.powerset), g W.card) =
       ∑ U ∈ P, ∑ i ∈ Finset.range (U.card+1), (U.card.choose i : ℝ)*g i := by
  let A := fun U : Block n => U.powerset.filter fun W => 0 < W.card
  have hd : (P : Set (Block n)).PairwiseDisjoint A := by
    intro U hU V hV ne
    apply Finset.disjoint_left.mpr
    intro W hWU hWV
    obtain ⟨hw,hpos⟩ := Finset.mem_filter.mp hWU
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
    exact Finset.disjoint_left.mp (h hU hV ne) (Finset.mem_powerset.mp hw hx)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hWV).1 hx)
  have hs : P.biUnion A ⊆ P.biUnion (fun U => U.powerset) := by
    intro W hW
    obtain ⟨U,hU,hw⟩ := Finset.mem_biUnion.mp hW
    exact Finset.mem_biUnion.mpr ⟨U,hU,(Finset.mem_filter.mp hw).1⟩
  have he : (∑ W ∈ P.biUnion A, g W.card) =
      ∑ W ∈ P.biUnion (fun U => U.powerset), g W.card := by
    apply Finset.sum_subset hs
    intro W hW ne
    obtain ⟨U,hU,hw⟩ := Finset.mem_biUnion.mp hW
    have h0 : W.card = 0 := by
      by_contra hn
      exact ne (Finset.mem_biUnion.mpr
        ⟨U,hU,Finset.mem_filter.mpr ⟨hw,Nat.pos_of_ne_zero hn⟩⟩)
    rw [h0,hz]
  rw [← he, Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl
  intro U _
  have he' : (∑ W ∈ A U, g W.card) = ∑ W ∈ U.powerset, g W.card := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro W hW ne
    have h0 : W.card = 0 := by
      by_contra hn
      exact ne (Finset.mem_filter.mpr ⟨hW,Nat.pos_of_ne_zero hn⟩)
    rw [h0,hz]
  rw [he',Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_powersetCard, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro W hW
  rw [(Finset.mem_powersetCard.mp hW).2]
theorem L44_aux32 (P : Fam n) (S : Block n) (K c : ℕ) (r : Profile)
    (hp : P ∈ shapes S K c r) (g : ℕ → ℝ) (hz : g 0 = 0) :
    (∑ W ∈ P.biUnion (fun U => U.powerset), g W.card) =
       ∑ i ∈ Finset.range (c+1), (∑ j ∈ Finset.Icc 1 c,
         (r j : ℝ) * (j.choose i : ℝ)) * g i := by
  have hd : disj P := by
    have h := hp
    simp only [shapes, bins, Finset.mem_filter] at h
    exact h.1.2.1
  rw [L44_aux31 P hd g hz, L44_aux20 P S hp (fun j =>
    ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*g i)]
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (s := Finset.range (c+1))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_subset
  · intro i hi
    have := Finset.mem_range.mp hi
    have := (Finset.mem_Icc.mp hj).2
    apply Finset.mem_range.mpr
    omega
  · intro i _ hi
    have hh : j < i := by
      have : ¬ i < j+1 := fun e => hi (Finset.mem_range.mpr e)
      omega
    rw [Nat.choose_eq_zero_of_lt hh, Nat.cast_zero, zero_mul, mul_zero]
set_option maxHeartbeats 2000000 in
theorem L44_aux33 (u : ThinSetup n A k H j r)
    (estimate :
      let c := A-1
      let M := n-A*j
      let f := edgesIn c r
      let q := (r c : ℝ) / nu (leftV H).card c
      let τ := 2*f/d n
      let σ := 2*q + 2*n/pwr c
      let D := f^2/d n + (r c : ℝ)^2/nu M c
      let R := powN n (498/1000)
      let E := Real.exp (-1000000)
      let F := -E*M/2000
      let v := fun i : ℕ => (↑(∑ l ∈ Finset.Icc 1 c, r l * l.descFactorial i) : ℝ) *
        (Real.exp ((Real.log 2 + τ) * d i + σ * (if 3*c < 4*i then 1 else 0)) - 1)
      0 < (M : ℝ) ∧
      ∃ (d₀ : ℝ) (T : ℕ → ℝ) (b : ℕ → ℝ) (t : ℕ → ℕ → ℝ),
        R^2/M ≤ d₀ ∧
        (b 0 = d₀ ∧ b 1 = -R/1000000 ∧ b 2 = -(M : ℝ)/1000000 ∧ b 3 = F) ∧
        (∀ l, t 0 l = 0 ∧ t 1 l = 3/1000000 * (l : ℝ) ∧
          t 2 l = (if 3*L n ≤ 2*(l : ℝ) then 0 else 5*(l : ℝ)) ∧
          t 3 l = (if 3*L n ≤ 2*(l : ℝ) then -T l else 1000001*(l : ℝ))) ∧
        (∑ m ∈ Finset.range 4, Real.exp (b m + ∑ i ∈ Finset.range (c+1),
          (∑ l ∈ Finset.Icc 1 c, (r l : ℝ)*(l.choose i : ℝ)) *
            (v i / (M : ℝ)^i * Real.exp (t m i)))) ≤ (1+eps n) * Real.exp D ∧
        ∀ P : Fam n, (∃ V ∈ matchings H j, P ∈ shapes (leftV V) (k-j) c r) →
        ∀ G ∈ (P.biUnion fun U => U.powerset).powerset, disj G →
        let y := ∑ W ∈ G, if 3*L n ≤ 2*(W.card : ℝ) then (W.card : ℝ) else 0
        (M : ℝ)/2000000 ≤ y → y ≤ (1-E)*M →
          y+((M : ℝ)-y)*Real.log (((M : ℝ)-y)/M) +
            (∑ W ∈ G, if 3*L n ≤ 2*(W.card : ℝ) then T W.card else 0) ≤ F) :
    (sparseTrial A k H j r).FarSum := by
  let c := A-1
  let M := n-A*j
  let f := edgesIn c r
  let q := (r c : ℝ) / nu (leftV H).card c
  let τ := 2*f/d n
  let σ := 2*q + 2*n/pwr c
  let D := f^2/d n + (r c : ℝ)^2/nu M c
  let R := powN n (498/1000)
  let E := Real.exp (-1000000)
  let F := -E*M/2000
  let v := fun i : ℕ => (↑(∑ l ∈ Finset.Icc 1 c, r l * l.descFactorial i) : ℝ) *
    (Real.exp ((Real.log 2 + τ) * d i + σ * (if 3*c < 4*i then 1 else 0)) - 1)
  have hv (i : ℕ) : 0 ≤ v i := by
    have hf : 0 ≤ f := Finset.sum_nonneg fun i _ => by unfold d; positivity
    have ht : 0 ≤ τ := by unfold τ d; positivity
    have hs : 0 ≤ σ := by unfold σ q nu pwr; positivity
    have ha : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
    rw [← Real.exp_zero, Real.exp_le_exp]
    unfold d
    split <;> positivity
  have v0 : v 0 = 0 := by simp [v,d]
  obtain ⟨hm,d₀,T,b,t,h0,hb,ht,cost,large⟩ := estimate
  apply L44_aux16 u
  intro c' M' f' q' τ' σ' D' Hmax P hp hP V hV rows w
  have hm' : (leftV V).card = M := L44_aux15 u V hV
  have hcost : (∑ i ∈ Finset.range 4, Real.exp (b i + ∑ W ∈ rows,
      v W.card / (M : ℝ)^W.card * Real.exp (t i W.card))) ≤ (1+eps n) * Real.exp D := by
    obtain ⟨V',_,hP'⟩ := hP
    refine le_trans (le_of_eq ?_) cost
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x => Real.exp (b i + x)) (L44_aux32 P (leftV V') (k-j) c r hP'
      (fun l => v l / (M : ℝ)^l * Real.exp (t i l)) (by simp [v0]))
  have hmass (G : Fam n) (hG : G ∈ rows.powerset) (hg : disj G)
      (hle : (unionV G).card ≤ M)
      (hc : (∑ W ∈ G, if 3*L n ≤ 2*(W.card : ℝ) then (W.card : ℝ) else 0)
        ≤ (1-E)*M) :=
    L44_aux30 M hm G hg hle d₀ F R T h0 b t hb ht hc
      (fun hy => large P hP G hG hg hy hc)
  obtain ⟨l,w',z,hz,hprod,hbudget⟩ :=
    L44_aux29 v rows hv M hm ((1-E)*M) ((1+eps n)*Real.exp D) b t hcost hmass
  refine ⟨l,w',z,hz,?_,hbudget⟩
  intro G hG hg hsub hc
  have hle : (unionV G).card ≤ M := (Finset.card_le_card hsub).trans hm'.le
  rw [hm']
  exact hprod G hG hg hle hc
theorem L44_aux34 (P G : Fam n) (hG : G ∈ (P.biUnion fun U => U.powerset).powerset)
    (hg : disj G) (hp : ∀ U ∈ P, (U.card : ℝ) < 3*L n) :
    let C := G.filter fun W => 3*L n ≤ 2*(W.card : ℝ)
    ∃ f : Block n → Block n, (∀ W ∈ C, f W ∈ P ∧ W ⊆ f W) ∧ Set.InjOn f C := by
  intro C
  have ex (W : Block n) (hW : W ∈ C) : ∃ U ∈ P, W ⊆ U := by
    obtain ⟨U,hU,hw⟩ := Finset.mem_biUnion.mp (Finset.mem_powerset.mp hG
      (Finset.mem_filter.mp hW).1)
    exact ⟨U,hU,Finset.mem_powerset.mp hw⟩
  choose! f hf using ex
  refine ⟨f,hf,?_⟩
  intro W hW V hV eq
  by_contra ne
  have hd := hg (Finset.mem_filter.mp hW).1 (Finset.mem_filter.mp hV).1 ne
  have hu : W ∪ V ⊆ f W := Finset.union_subset_iff.mpr
    ⟨(hf W hW).2,by rw [eq]; exact (hf V hV).2⟩
  have he := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hd] at he
  have hs : (W.card : ℝ) + V.card ≤ (f W).card := by exact_mod_cast he
  linarith only [hs,hp _ (hf W hW).1,(Finset.mem_filter.mp hW).2,
    (Finset.mem_filter.mp hV).2]
set_option maxHeartbeats 800000 in
theorem L44_aux35 (P C : Fam n) (f : Block n → Block n)
    (hf : ∀ W ∈ C, f W ∈ P ∧ W ⊆ f W) (inj : Set.InjOn f C)
    (T : ℕ → ℝ) (m a v z R : ℝ) (hm : 0 ≤ m) (hR : 0 ≤ R)
    (hr : ∀ U ∈ P, (U.card : ℝ) - m ≤ 3)
    (htot : (∑ U ∈ P, (U.card : ℝ)) = (P.card : ℝ) * m)
    (htilt : (∑ U ∈ C.image f, a * ((U.card : ℝ)-m)) ≤
        ((P.card : ℝ)-(C.image f).card)*(z-1) + P.card*v)
    (hrow : ∀ W ∈ C, T W.card + W.card ≤
      m/2*(a*((f W).card-m)) + (m-W.card)*((z-1)/2) + R*(m-(f W).card+6)) :
    (∑ W ∈ C, T W.card) + (∑ W ∈ C, (W.card : ℝ)) ≤
      ((P.card : ℝ)*m-(∑ W ∈ C, (W.card : ℝ)))*((z-1)/2) +
        (P.card : ℝ)*m*v/2 + 6*P.card*R := by
  have hs : C.image f ⊆ P := Finset.image_subset_iff.mpr (fun W hW => (hf W hW).1)
  have herr : (∑ W ∈ C, R*(m-(f W).card+6)) ≤ 6*P.card*R := by
    rw [← Finset.sum_image (f := fun U => R*(m-U.card+6)) inj]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs ?_) ?_
    · intro U hU _
      exact mul_nonneg hR (by linarith only [hr U hU])
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, htot,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    exact le_of_eq (by ring)
  rw [Finset.sum_image inj, Finset.card_image_iff.mpr inj] at htilt
  have ht := mul_le_mul_of_nonneg_left htilt (show 0 ≤ m/2 by positivity)
  have h := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul] at h
  linarith only [h,ht,herr]
set_option maxHeartbeats 800000 in
theorem L44_aux36 (a L B m g κ h u R z : ℝ)
    (ha : 69/100 ≤ a) (ha' : a ≤ 1) (hL : 100*R ≤ L)
    (hR : 0 ≤ R) (hz : |z-1| ≤ R) (hk' : κ ≤ R)
    (hb : B-m ≤ 3) (hu : u ≤ B) (hu' : |u-m| ≤ R)
    (hh : 3*L ≤ 2*h) (hh' : h ≤ u)
    (he : h*(m-g) ≤ R) :
    a/2*h*(h-g) + κ*(B-h+1) ≤
      m/2*(a*(u-m)) + (m-h)*((z-1)/2) + 5*R*(m-u+6) := by
  have ha0 : 0 ≤ a/2 := by linarith
  have ha1 : a/2 ≤ 1 := by linarith
  have r := abs_le.mp hu'
  have hn : 3 ≤ m-u+6 := by linarith
  have h1 : (u-m)^2 ≤ R*(m-u+6) := by
    have hx : |u-m| ≤ m-u+6 := abs_le.mpr ⟨by linarith,by linarith⟩
    have h := mul_le_mul hu' hx (abs_nonneg _) hR
    rw [← sq] at h
    simpa using h
  have h2 : a/2*(h+u-m) ≥ 2*R := by
    have ht : 100*R ≤ h+u-m := by linarith only [r.1,hL,hR,hh]
    have h := mul_le_mul (show 69/200 ≤ a/2 by linarith) ht
      (by positivity) ha0
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hh')
  have h4 := mul_le_mul ha1 h1 (sq_nonneg _) zero_le_one
  have h5 := (mul_le_mul_of_nonneg_left he ha0).trans (mul_le_mul_of_nonneg_right ha1 hR)
  have h6 := mul_le_mul hk' (show B-h+1 ≤ (m-u+6)+(u-h) by linarith)
    (show 0 ≤ B-h+1 by linarith) hR
  have h7 : -(m-h)*(z-1) ≤ R*((m-u+6)+(u-h)) := by
    have h8 : |m-h| ≤ (m-u+6)+(u-h) :=
      abs_le.mpr ⟨by linarith,by linarith⟩
    have hbnd := mul_le_mul hz h8 (abs_nonneg _) hR
    rw [← abs_mul] at hbnd
    linarith only [(neg_le_abs ((z-1)*(m-h))).trans hbnd]
  have h8 := mul_le_mul_of_nonneg_left hn hR
  linarith only [h3,h4,h5,h6,h7,h8,hR,mul_nonneg hR (sub_nonneg.mpr hh')]
theorem L44_aux37 (a L B g κ h R : ℝ)
    (ha : 69/100 ≤ a) (hL : 2000*R ≤ L)
    (hR : 0 ≤ R) (hk : κ ≤ R) (hb : B-g ≤ 2386/1000)
    (hh : 3*L ≤ 2*h) (hh' : h ≤ B) :
    a/2*h*(h-g) + κ*(B-h+1) ≤ (a/2*(2386/1000)+1/2000)*h := by
  have hn : 0 ≤ h := by linarith
  have h0 : 0 ≤ a/2 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hb (mul_nonneg h0 hn)
  have h2 : κ ≤ a/2*h := by
    linarith only [hk, hL, hR, hh, mul_le_mul_of_nonneg_right ha hn]
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hh')
  linarith only [h1,h3,hk,hh,hL,hR]
set_option maxHeartbeats 1200000 in
theorem L44_aux38 (P C : Fam n) (f : Block n → Block n)
    (hf : ∀ W ∈ C, f W ∈ P ∧ W ⊆ f W) (inj : Set.InjOn f C)
    (T : ℕ → ℝ) (m M E R : ℝ) (hm : 0 ≤ m) (hM : 0 < M)
    (he : 0 < E) (he' : E ≤ 1/2000000) (hR : 0 ≤ R)
    (hR' : 6*P.card*R ≤ E*M/2000)
    (hr : ∀ U ∈ P, (U.card : ℝ) - m ≤ 3)
    (hM' : (P.card : ℝ)*m = M)
    (htot : (∑ U ∈ P, (U.card : ℝ)) = M)
    (h1 : ∀ W ∈ C, T W.card + W.card ≤
      (Real.log 2/2*(2386/1000)+1/2000)*(W.card : ℝ))
    (hlt :
      let y := ∑ W ∈ C, (W.card : ℝ)
      let t := (M-y)/M
      let z := 361/1000 - Real.log t
      t ≤ 695/1000 →
      (∑ U ∈ C.image f, Real.log 2 * ((U.card : ℝ)-m)) ≤
        ((P.card : ℝ)-(C.image f).card)*(z-1) + P.card*t ∧
      ∀ W ∈ C, T W.card + W.card ≤
        m/2*(Real.log 2*((f W).card-m)) + (m-W.card)*((z-1)/2) + R*(m-(f W).card+6)) :
    let y := ∑ W ∈ C, (W.card : ℝ)
    M/2000000 ≤ y → y ≤ (1-E)*M →
    y+(M-y)*Real.log ((M-y)/M) + (∑ W ∈ C, T W.card) ≤ -E*M/2000 := by
  intro y hy hy'
  let p := y/M
  let t := (M-y)/M
  have ht : E ≤ t := (le_div_iff₀ hM).mpr (by linarith only [hy'])
  have ty : M*t = M-y := mul_div_cancel₀ _ hM.ne'
  have py : M*p = y := mul_div_cancel₀ _ hM.ne'
  have ep : E*M ≤ y := (mul_le_mul_of_nonneg_right he' hM.le).trans (by linarith)
  by_cases h : t ≤ 695/1000
  · let z := 361/1000 - Real.log t
    obtain ⟨hh,hrow⟩ := hlt h
    have hsum := L44_aux35 P C f hf inj T m (Real.log 2) t z R hm hR hr
      (htot.trans hM'.symm) hh hrow
    rw [hM'] at hsum
    change (∑ W ∈ C, T W.card) + y ≤ (M-y)*((z-1)/2) + M*t/2 + 6*P.card*R at hsum
    have hneg := mul_le_mul_of_nonneg_left (L44_aux19 t E ht he h) hM.le
    have ht' := congrArg (fun x => x * Real.log t) ty
    change M*t * Real.log t = (M-y) * Real.log t at ht'
    unfold z at hsum
    change y+(M-y)*Real.log t + _ ≤ _
    linarith only [hneg,hsum,ht',ty,hR']
  · have hy0 : 0 ≤ y := by linarith
    have pe : 1-p = t := by unfold t p; field_simp
    have hp : p ≤ 305/1000 := by linarith
    have ph := L44_aux18 p (div_nonneg hy0 hM.le) hp
    rw [pe] at ph
    have neg := mul_le_mul_of_nonneg_left ph hM.le
    have ha := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at ha
    have ht' := congrArg (fun x => x * Real.log t) ty
    have hp' := congrArg (fun x => x * Real.log 2) py
    change M*t * Real.log t = (M-y) * Real.log t at ht'
    change M*p * Real.log 2 = y * Real.log 2 at hp'
    change (∑ W ∈ C, T W.card) + y ≤ _ * y at ha
    change y+(M-y)*Real.log t + _ ≤ _
    linarith only [ha,neg,ht',hp',ty,py,ep]
set_option maxHeartbeats 2200000 in
theorem L44_aux39 {M K c : ℕ} (h : Rounded n M K c r)
    (hg : SubGaussian M K c) (hz : Saddle M K c (zeta M K c))
    (S : Block n) (P G : Fam n) (hp : P ∈ shapes S K c r)
    (hS : S.card = M) (hK : 0 < K) (hM : 0 < (M : ℝ))
    (hG : G ∈ (P.biUnion fun U => U.powerset).powerset) (hd : disj G)
    (R κ : ℝ) (hr : 1000001 ≤ R) (hr' : 2000*R ≤ L n)
    (hk' : κ ≤ R)
    (he : 30*K*R ≤ Real.exp (-1000000)*M/2000)
    (hb : (c : ℝ) < 3*L n) (hb' : (c : ℝ)-g n ≤ 2386/1000)
    (hu : (c : ℝ)-(M : ℝ)/K ≤ 3)
    (hm : ∀ l : ℕ, l ≤ c → (l : ℝ)*((M : ℝ)/K - g n) ≤ R)
    (hl : 10 * Real.sqrt (L n) ≤ R)
    (herr : K * Real.exp (3*(Real.log 2)^2/4) +
      (L n)^4 * Real.exp (Real.log 2 * (10 * Real.sqrt (L n))) ≤
      K * Real.exp (361/1000)) :
    let T := fun i : ℕ => -(i : ℝ) + Real.log 2/2*i*(i-g n) + κ*(c-(i : ℝ)+1)
    let y := ∑ W ∈ G, if 3*L n ≤ 2*(W.card : ℝ) then (W.card : ℝ) else 0
    (M : ℝ)/2000000 ≤ y → y ≤ (1-Real.exp (-1000000))*M →
      y+((M : ℝ)-y)*Real.log (((M : ℝ)-y)/M) +
        (∑ W ∈ G, if 3*L n ≤ 2*(W.card : ℝ) then T W.card else 0) ≤
      -Real.exp (-1000000)*M/2000 := by
  intro T
  let m := (M : ℝ)/K
  let E := Real.exp (-1000000)
  let C := G.filter fun W => 3*L n ≤ 2*(W.card : ℝ)
  have mem := hp
  simp only [shapes, bins, Finset.mem_filter] at mem
  have hpK : P.card = K := mem.1.2.2.2.1
  have size (U : Block n) (hU : U ∈ P) : 1 ≤ U.card ∧ U.card ≤ c :=
    mem.1.2.2.2.2 U hU
  have hu' (U : Block n) (hU : U ∈ P) : (U.card : ℝ) ≤ c :=
    Nat.cast_le.mpr (size U hU).2
  have range (U : Block n) (hU : U ∈ P) : |(U.card : ℝ)-m| ≤ R := by
    have hi := Finset.mem_Icc.mpr (size U hU)
    refine (h.2.2.1 U.card hi ?_).trans hl
    rw [← mem.2 U.card hi]
    exact Finset.card_pos.mpr ⟨U,Finset.mem_filter.mpr ⟨hU,rfl⟩⟩
  obtain ⟨f,hf,inj⟩ := L44_aux34 P G hG hd (fun U hU => (hu' U hU).trans_lt hb)
  have ep : 0 < E := Real.exp_pos _
  have es : E ≤ 1/2000000 := by
    unfold E
    rw [Real.exp_neg, ← one_div]
    have hs : (2000000 : ℝ) ≤ Real.exp 1000000 := by
      rw [show (1000000 : ℝ) = 500000 + 500000 by norm_num,Real.exp_add]
      have he := Real.add_one_le_exp 500000
      exact le_trans (by norm_num) (mul_le_mul he he (by norm_num) (Real.exp_pos _).le)
    exact one_div_le_one_div_of_le (by norm_num) hs
  have htot : (∑ U ∈ P, (U.card : ℝ)) = M := by
    have eq : (unionV P).card = M := by rw [mem.1.2.2.1,hS]
    unfold unionV at eq
    rw [Finset.card_biUnion (show (P : Set (Block n)).PairwiseDisjoint id from mem.1.2.1)] at eq
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast eq
  have hM' : (P.card : ℝ)*m = M := by
    rw [hpK]
    exact mul_div_cancel₀ _ (Nat.cast_pos.mpr hK : (0 : ℝ) < K).ne'
  have hR : 0 ≤ R := by linarith
  have ha : 69/100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have ha' : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hc (W : Block n) (hW : W ∈ C) : W.card ≤ c :=
    (Finset.card_le_card (hf W hW).2).trans (size _ (hf W hW).1).2
  have h1 (W : Block n) (hW : W ∈ C) : T W.card + W.card ≤
      (Real.log 2/2*(2386/1000)+1/2000)*(W.card : ℝ) := by
    have t := L44_aux37 (Real.log 2) (L n) c (g n) κ W.card R ha hr' hR hk' hb'
      (Finset.mem_filter.mp hW).2 (Nat.cast_le.mpr (hc W hW))
    unfold T
    linarith only [t]
  intro y hy hy'
  have ey : y = ∑ W ∈ C, (W.card : ℝ) := by
    unfold C
    rw [Finset.sum_filter]
  have eT : (∑ W ∈ G, if 3*L n ≤ 2*(W.card : ℝ) then T W.card else 0) =
      ∑ W ∈ C, T W.card := by unfold C; rw [Finset.sum_filter]
  rw [ey] at hy hy'
  rw [ey,eT]
  refine L44_aux38 P C f hf inj T m M E (5*R) (by unfold m; positivity) hM ep es
    (by positivity) (by rw [hpK]; linarith only [he])
    (fun U hU => by unfold m; linarith only [hu,hu' U hU]) hM' htot h1 ?_ hy hy'
  intro y' t z ht
  have ht0 : E ≤ t := (le_div_iff₀ hM).mpr (by unfold y' E; linarith only [hy'])
  have hz' : |z-1| ≤ R := by
    have lo := Real.log_le_log ep ht0
    unfold E at lo
    rw [Real.log_exp] at lo
    have hi := (Real.log_le_log (ep.trans_le ht0) ht).trans L44_aux17
    unfold z
    rw [abs_le]
    constructor <;> linarith only [lo,hi,hr]
  constructor
  · rw [hpK]
    exact L44_aux22 P (C.image f) S hp hS hK
      (Finset.image_subset_iff.mpr fun W hW => (hf W hW).1)
      (Real.log 2) (361/1000) t (ep.trans_le ht0) ((L44_aux21 h hg hz P S hp).trans herr)
  intro W hW
  have t' := L44_aux36 (Real.log 2) (L n) c m (g n) κ W.card (f W).card R z
    ha ha' (by linarith only [hr',hR]) hR hz' hk' hu (hu' _ (hf W hW).1)
    (range _ (hf W hW).1) (Finset.mem_filter.mp hW).2
    (Nat.cast_le.mpr (Finset.card_le_card (hf W hW).2)) (hm _ (hc W hW))
  unfold T
  linarith only [t']
theorem L44_aux40 (η D : ℝ) (hη : 0 < η) (he : η ≤ 1/4) :
    Real.exp (D + 2*η) ≤ (1+4*η)*Real.exp D := by
  have bound := Real.exp_bound_div_one_sub_of_interval
    (show 0 ≤ 2*η by positivity) (by linarith)
  have e : Real.exp (2*η) ≤ 1+4*η := by
    refine bound.trans ((div_le_iff₀ (by linarith : 0 < 1-2*η)).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right he hη.le]
  rw [Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_right e (Real.exp_pos _).le
theorem L44_aux41 (η x : ℝ) (hη : 0 < η) (hx : x ≤ -(1/η)) :
    Real.exp x ≤ η := by
  refine (Real.exp_le_exp.mpr hx).trans ?_
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/η)) hη.le
  rw [mul_add, mul_div_cancel₀ _ hη.ne'] at h
  linarith only [h,hη]
set_option maxHeartbeats 600000 in
theorem L44_aux42 (η D ε : ℝ) (hη : 0 < η) (he : η ≤ 1/4) (he' : 7*η ≤ ε)
    (hD : 0 ≤ D) (X : ℕ → ℝ)
    (h0 : X 0 ≤ D+2*η) (h1 : X 1 ≤ -(1/η))
    (h2 : X 2 ≤ -(1/η)) (h3 : X 3 ≤ -(1/η)) :
    (∑ i ∈ Finset.range 4, Real.exp (X i)) ≤ (1 + ε) * Real.exp D := by
  have h := (Real.exp_le_exp.mpr h0).trans (L44_aux40 η D hη he)
  have hd : 1 ≤ Real.exp D := by rw [← Real.exp_zero, Real.exp_le_exp]; exact hD
  have t := mul_le_mul_of_nonneg_left hd hη.le
  have u := mul_le_mul_of_nonneg_right he' (Real.exp_pos D).le
  simp only [Finset.sum_range_succ, Finset.sum_empty, Finset.range_zero, zero_add]
  linarith only [h,L44_aux41 _ _ hη h1,L44_aux41 _ _ hη h2,
    L44_aux41 _ _ hη h3,t,u]
set_option maxHeartbeats 1200000 in
theorem L44_aux43 (c : ℕ) (W T : ℕ → ℝ)
    (η D ε R M E X Y K : ℝ)
    (hη : 0 < η) (he : η ≤ 1/4) (he' : 7*η ≤ ε) (hD : 0 ≤ D)
    (h1 : X + 1/η ≤ R/1000000)
    (h2 : X + Y + 1/η ≤ M/1000000)
    (h3 : K + Y + 1/η ≤ E*M/2000)
    (hw : ∀ i : ℕ, 0 ≤ W i)
    (base : (∑ i ∈ Finset.range (c+1), W i) ≤ D + η)
    (med : (∑ i ∈ Finset.range (c+1), W i * Real.exp (3/1000000 * i)) ≤ X)
    (small : (∑ i ∈ Finset.range (c+1),
      if 3*L n ≤ 2*(i : ℝ) then 0 else W i * Real.exp (1000001*i)) ≤ Y)
    (big : (∑ i ∈ Finset.range (c+1),
      if 3*L n ≤ 2*(i : ℝ) then W i * Real.exp (-T i) else 0) ≤ K) :
    let b := fun i : ℕ => if i = 0 then η else if i = 1 then -R/1000000 else
      if i = 2 then -M/1000000 else -E*M/2000
    let t := fun i j : ℕ => if i = 0 then (0 : ℝ) else if i = 1 then 3/1000000*j else
      if i = 2 then (if 3*L n ≤ 2*(j : ℝ) then 0 else 5*j) else
        (if 3*L n ≤ 2*(j : ℝ) then -T j else 1000001*j)
    (∑ m ∈ Finset.range 4, Real.exp (b m +
      ∑ i ∈ Finset.range (c+1), W i * Real.exp (t m i))) ≤ (1+ε) * Real.exp D := by
  intro b t
  let s := Finset.range (c+1)
  let S := fun i : ℕ => if 3*L n ≤ 2*(i : ℝ) then (0 : ℝ) else W i * Real.exp (1000001*i)
  let B := fun i : ℕ => if 3*L n ≤ 2*(i : ℝ) then W i * Real.exp (-T i) else 0
  let C := fun i : ℕ => W i * Real.exp (3/1000000*i)
  have bound2 : (∑ i ∈ s, W i * Real.exp (t 2 i)) ≤ X + Y := by
    have h : (∑ i ∈ s, C i) + ∑ i ∈ s, S i ≤ X + Y := add_le_add med small
    refine le_trans ?_ h
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hn : 0 ≤ (i : ℝ) := by positivity
    have hc : 0 ≤ C i := mul_nonneg (hw i) (Real.exp_pos _).le
    by_cases hi : 3*L n ≤ 2*(i : ℝ)
    · simp only [t, S, if_pos hi, add_zero]
      norm_num
      unfold C
      exact le_trans (le_of_eq (mul_one (W i)).symm)
        (mul_le_mul_of_nonneg_left (by rw [← Real.exp_zero, Real.exp_le_exp]; positivity) (hw i))
    · refine le_trans ?_ (le_add_of_nonneg_left hc)
      simp only [t,S,if_neg hi]
      norm_num
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hw i)
  have bound3 : (∑ i ∈ s, W i * Real.exp (t 3 i)) ≤ K + Y := by
    have h : (∑ i ∈ s, B i) + ∑ i ∈ s, S i ≤ K + Y := add_le_add big small
    refine le_trans ?_ h
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : 3*L n ≤ 2*(i : ℝ) <;> simp [t,B,S,hi]
  apply L44_aux42 η D ε hη he he' hD
    (fun m => b m + ∑ i ∈ s, W i * Real.exp (t m i))
  · simp [b,t,s]
    linarith only [base]
  · have hh : (∑ i ∈ s, W i * Real.exp (t 1 i)) ≤ X := by simpa [t,s] using med
    rw [show b 1 = -R/1000000 by simp [b]]
    linarith only [h1,hh]
  · rw [show b 2 = -M/1000000 by simp [b]]
    linarith only [h2,bound2]
  · rw [show b 3 = -E*M/2000 by simp [b]]
    linarith only [h3,bound3]
set_option maxHeartbeats 3000000 in
theorem L44_aux44 (cat : Catalog n) (u : ThinSetup n A k H j r)
    (estimate :
      let c := A-1
      let M := n-A*j
      let f := edgesIn c r
      let q := (r c : ℝ) / nu (leftV H).card c
      let τ := 2*f/d n
      let σ := 2*q + 2*n/pwr c
      let D := f^2/d n + (r c : ℝ)^2/nu M c
      let R := powN n (498/1000)
      let E := Real.exp (-1000000)
      let K := k-j
      let v := fun i : ℕ => (↑(∑ l ∈ Finset.Icc 1 c, r l * l.descFactorial i) : ℝ) *
        (Real.exp ((Real.log 2 + τ) * d i + σ * (if 3*c < 4*i then 1 else 0)) - 1)
      let W := fun i : ℕ => (∑ l ∈ Finset.Icc 1 c, (r l : ℝ)*(l.choose i : ℝ)) *
        (v i / (M : ℝ)^i)
      Params n M K c ∧ 0 < (M : ℝ) ∧
      ∃ Z κ η X Y : ℝ,
        let T := fun i : ℕ => -(i : ℝ) + Real.log 2/2*i*(i-g n) + κ*(c-(i : ℝ)+1)
        1000001 ≤ Z ∧ 2000*Z ≤ L n ∧ κ ≤ Z ∧ 30*K*Z ≤ E*M/2000 ∧
        (c : ℝ) < 3*L n ∧ (c : ℝ)-g n ≤ 2386/1000 ∧
        (∀ l : ℕ, l ≤ c → (l : ℝ)*((M : ℝ)/K - g n) ≤ Z) ∧
        10 * Real.sqrt (L n) ≤ Z ∧
        K * Real.exp (3*(Real.log 2)^2/4) +
          (L n)^4 * Real.exp (Real.log 2 * (10 * Real.sqrt (L n))) ≤
          K * Real.exp (361/1000) ∧
        R^2/M ≤ η ∧ 0 < η ∧ η ≤ 1/4 ∧ 7*η ≤ eps n ∧
        X + 1/η ≤ R/1000000 ∧ X + Y + 1/η ≤ (M : ℝ)/1000000 ∧
        K + Y + 1/η ≤ E*M/2000 ∧
        (∑ i ∈ Finset.range (c+1), W i) ≤ D + η ∧
        (∑ i ∈ Finset.range (c+1), W i * Real.exp (3/1000000 * i)) ≤ X ∧
        (∑ i ∈ Finset.range (c+1),
          if 3*L n ≤ 2*(i : ℝ) then 0 else W i * Real.exp (1000001*i)) ≤ Y ∧
        (∑ i ∈ Finset.range (c+1),
          if 3*L n ≤ 2*(i : ℝ) then W i * Real.exp (-T i) else 0) ≤ K) :
    (sparseTrial A k H j r).FarSum := by
  let c := A-1
  let M := n-A*j
  let f := edgesIn c r
  let q := (r c : ℝ) / nu (leftV H).card c
  let τ := 2*f/d n
  let σ := 2*q + 2*n/pwr c
  let D := f^2/d n + (r c : ℝ)^2/nu M c
  let R := powN n (498/1000)
  let E := Real.exp (-1000000)
  let K := k-j
  let v := fun i : ℕ => (↑(∑ l ∈ Finset.Icc 1 c, r l * l.descFactorial i) : ℝ) *
    (Real.exp ((Real.log 2 + τ) * d i + σ * (if 3*c < 4*i then 1 else 0)) - 1)
  let W := fun i : ℕ => (∑ l ∈ Finset.Icc 1 c, (r l : ℝ)*(l.choose i : ℝ)) *
    (v i / (M : ℝ)^i)
  obtain ⟨par,hm,Z,κ,η,X,Y,hZ,hZ',hk,herr,hc,hc',hl,hs,hmgf,hR,
    hη,hη',heps,h1,h2,h3,base,med,small,big⟩ := estimate
  let T := fun i : ℕ => -(i : ℝ) + Real.log 2/2*i*(i-g n) + κ*(c-(i : ℝ)+1)
  let b := fun i : ℕ => if i = 0 then η else if i = 1 then -R/1000000 else
    if i = 2 then -(M : ℝ)/1000000 else -E*M/2000
  let t := fun i j : ℕ => if i = 0 then (0 : ℝ) else if i = 1 then 3/1000000*j else
    if i = 2 then (if 3*L n ≤ 2*(j : ℝ) then 0 else 5*j) else
      (if 3*L n ≤ 2*(j : ℝ) then -T j else 1000001*j)
  have hD : 0 ≤ D := by unfold D d nu; positivity
  have hW (i : ℕ) : 0 ≤ W i := by
    have hf : 0 ≤ f := Finset.sum_nonneg fun i _ => by unfold d; positivity
    have ht : 0 ≤ τ := by unfold τ d; positivity
    have hs' : 0 ≤ σ := by unfold σ q nu pwr; positivity
    have ha : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    unfold W v
    apply mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (Nat.cast_nonneg _)
    apply sub_nonneg.mpr
    rw [← Real.exp_zero, Real.exp_le_exp]
    unfold d
    split <;> positivity
  apply L44_aux33 u
  refine ⟨hm,η,T,b,t,hR,by simp [b,R,M,E],by intro l; simp [t],?_,?_⟩
  · have hb := L44_aux43 c W T η D (eps n) R M E X Y K hη hη' heps hD h1 h2 h3
      hW base med small big
    refine le_trans (le_of_eq ?_) hb
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun x => Real.exp (b i + x))
    apply Finset.sum_congr rfl
    intro l _
    exact (mul_assoc _ _ _).symm
  intro P hP G hG hd
  obtain ⟨V,hV,hP⟩ := hP
  have hK : 0 < K := par.2.2.1
  have hup : (c : ℝ)-(M : ℝ)/K ≤ 3 := par.2.2.2.2.2
  obtain ⟨hz,hg,_⟩ := cat M K c par
  exact L44_aux39 u.profile.1 hg (Classical.epsilon_spec hz.exists) (leftV V) P G hP
    (L44_aux15 u V hV) hK hm hG hd Z κ hZ hZ' hk herr hc hc' hup hl hs hmgf
theorem L44_aux45 (m n : ℕ) (h : 2^m ≤ n) :
    (m : ℝ) ≤ L n := by
  have hh : (2 : ℝ)^m ≤ n := by exact_mod_cast h
  have hx := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hx
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hx
theorem L44_aux46 (hn : cutoff ≤ n) :
    0 < L n ∧ (1000000000000 : ℝ) ≤ Real.log (L n) := by
  let f := fun m : ℕ => 2^m
  have hstep (m : ℕ) : m ≤ f m := (Nat.lt_two_pow_self).le
  have hlow (k : ℕ) : 10000 ≤ f^[k] 10000 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hstep _)
  let m := f^[3] 10000
  have hm : 2^41 ≤ m := by
    unfold m
    rw [show (3 : ℕ) = 2+1 by decide, Function.iterate_succ_apply']
    exact Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2)
      ((by decide : 41 ≤ 10000).trans (hlow 2))
  have h : 2^(2^m) ≤ n := by
    change f^[5] 10000 ≤ n at hn
    rw [show (5 : ℕ) = 4+1 by decide, Function.iterate_succ_apply',
        show (4 : ℕ) = 3+1 by decide, Function.iterate_succ_apply'] at hn
    exact hn
  have hL : (2 : ℝ)^m ≤ L n := by
    have hl := L44_aux45 _ _ h
    rw [Nat.cast_pow, Nat.cast_ofNat] at hl
    exact hl
  have hl0 : (0 : ℝ) < 2^m := by positivity
  refine ⟨hl0.trans_le hL, le_trans ?_ (Real.log_le_log hl0 hL)⟩
  rw [Real.log_pow]
  have hmr : (2 : ℝ)^41 ≤ m := by exact_mod_cast hm
  have h2 : 69/100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  exact le_trans (by norm_num) (mul_le_mul hmr h2 (by norm_num) (Nat.cast_nonneg _))
theorem L44_aux47 (m : ℕ) (hm : 0 < m) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ)*Real.log m - m + 1 + Real.log m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      norm_num
    have hm' := Nat.pos_of_ne_zero h
    have h0 : 0 < (m : ℝ) := Nat.cast_pos.mpr hm'
    have hx : 0 < (m : ℝ)+1 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos h0 hx)
    rw [Real.log_div h0.ne' hx.ne'] at hl
    have ha := mul_le_mul_of_nonneg_right hl hx.le
    rw [sub_mul ((m : ℝ)/(m+1)), div_mul_cancel₀ _ hx.ne'] at ha
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.log_mul hx.ne' (Nat.cast_pos.mpr (Nat.factorial_pos m) : (0 : ℝ) < _).ne']
    linarith only [ih hm',ha]
theorem L44_aux48 (m : ℕ) (hm : 0 < m) :
    (m : ℝ)*Real.log m - m ≤ Real.log (m.factorial : ℝ) := by
  have hx : 0 < (m : ℝ) := by exact_mod_cast hm
  have h := L44_aux24 m m hx le_rfl
  rw [Nat.descFactorial_self, Real.log_div (by positivity)
    (Nat.cast_pos.mpr (Nat.factorial_pos m) : (0 : ℝ) < _).ne',
    Real.log_pow, sub_self, zero_mul, add_zero] at h
  linarith only [h]
theorem L44_aux49 (c M i : ℕ) (r : Profile) (w : ℝ) :
    (∑ l ∈ Finset.Icc 1 c, (r l : ℝ)*(l.choose i : ℝ)) *
      ((↑(∑ l ∈ Finset.Icc 1 c, r l * l.descFactorial i) : ℝ) * w / (M : ℝ)^i) =
      (∑ l ∈ Finset.Icc 1 c, (r l : ℝ)*(l.choose i : ℝ))^2 *
        i.factorial * w / (M : ℝ)^i := by
  have e : (↑(∑ l ∈ Finset.Icc 1 c, r l * l.descFactorial i) : ℝ) =
      (∑ l ∈ Finset.Icc 1 c, (r l : ℝ)*(l.choose i : ℝ)) * i.factorial := by
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul]
    ring
  rw [e]
  ring
theorem L44_aux50 (c M : ℕ) (r : Profile) (τ σ : ℝ) (hc : 3 ≤ c) :
    let w := Real.exp ((Real.log 2+τ)*d 2 + σ*(if 3*c < 4*2 then 1 else 0))-1
    (∑ l ∈ Finset.Icc 1 c, (r l : ℝ)*(l.choose 2 : ℝ)) *
      ((↑(∑ l ∈ Finset.Icc 1 c, r l * l.descFactorial 2) : ℝ) * w / (M : ℝ)^2) =
      2*(edgesIn c r)^2 * (2*Real.exp τ-1) / (M : ℝ)^2 := by
  intro w
  rw [L44_aux49]
  have he : w = 2*Real.exp τ-1 := by
    unfold w
    rw [if_neg (by omega : ¬ 3*c < 4*2), show d 2 = 1 by norm_num [d],
      mul_one, mul_zero, add_zero, Real.exp_add, Real.exp_log (by norm_num)]
  rw [he, show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat]
  unfold edgesIn d
  ring
theorem L44_aux51 (c M : ℕ) (hc : c ≤ M) (h : 0 < c) :
    0 < nu M c ∧
      ((c.factorial : ℝ)*Real.exp (Real.log 2 * d c) / (M : ℝ)^c) * nu M c ≤ 1 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast h.trans_le hc
  have ht : 0 < (M.choose c : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hc)
  have he : (2 : ℝ)^(-d c) = (Real.exp (Real.log 2 * d c))⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_neg, Real.exp_neg]
  unfold nu
  rw [he]
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (M : ℝ)^c), one_mul]
  have hn := (Nat.cast_le (α := ℝ)).mpr (Nat.descFactorial_le_pow M c)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_pow] at hn
  refine le_trans (le_of_eq ?_) hn
  have hp := Real.exp_pos (Real.log 2*d c)
  field_simp
theorem L44_aux52 (c M : ℕ) (r : Profile) (τ σ : ℝ)
    (hc : c ≤ M) (h : 0 < c) :
    let w := Real.exp ((Real.log 2+τ)*d c + σ*(if 3*c < 4*c then 1 else 0))-1
    (∑ l ∈ Finset.Icc 1 c, (r l : ℝ)*(l.choose c : ℝ)) *
      ((↑(∑ l ∈ Finset.Icc 1 c, r l * l.descFactorial c) : ℝ) * w / (M : ℝ)^c) ≤
      (r c : ℝ)^2/nu M c * Real.exp (τ*d c + σ) := by
  intro w
  rw [L44_aux49]
  have e : (∑ l ∈ Finset.Icc 1 c, (r l : ℝ)*(l.choose c : ℝ)) = r c := by
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_Icc.mpr ⟨h,le_rfl⟩)]
    · simp
    intro l hl ne
    have hle := (Finset.mem_Icc.mp hl).2
    rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_ne hle ne), Nat.cast_zero, mul_zero]
  rw [e]
  have he : w ≤ Real.exp (Real.log 2*d c) * Real.exp (τ*d c + σ) := by
    unfold w
    rw [if_pos (by omega : 3*c < 4*c), mul_one, add_mul, add_assoc, Real.exp_add]
    exact sub_le_self _ zero_le_one
  obtain ⟨hn,hb⟩ := L44_aux51 c M hc h
  have hm : 0 < (M : ℝ) := by exact_mod_cast h.trans_le hc
  have hu := (le_div_iff₀ hn).mpr hb
  have h1 := mul_le_mul_of_nonneg_left hu (sq_nonneg (r c : ℝ))
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (τ*d c+σ)).le
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (r c : ℝ)^2*c.factorial)) (by positivity : 0 ≤ (M : ℝ)^c)) ?_
  convert h2 using 1 <;> ring
theorem L44_aux53 (K c i : ℕ) (r : Profile)
    (hr : (∑ l ∈ Finset.Icc 1 c, r l) = K) :
    (∑ l ∈ Finset.Icc 1 c, (r l : ℝ)*(l.choose i : ℝ)) ≤
      (K : ℝ) * (c.choose i : ℝ) := by
  rw [← hr, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l hl
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.choose_le_choose i (Finset.mem_Icc.mp hl).2))
    (Nat.cast_nonneg _)
theorem L44_aux54 (M K c i : ℕ) (r : Profile) (τ σ : ℝ)
    (hr : (∑ l ∈ Finset.Icc 1 c, r l) = K)
    (he : τ*d i + σ*(if 3*c < 4*i then 1 else 0) ≤ Real.log 2) :
    let w := Real.exp ((Real.log 2+τ)*d i + σ*(if 3*c < 4*i then 1 else 0))-1
    (∑ l ∈ Finset.Icc 1 c, (r l : ℝ)*(l.choose i : ℝ)) *
      ((↑(∑ l ∈ Finset.Icc 1 c, r l * l.descFactorial i) : ℝ) * w / (M : ℝ)^i) ≤
      2*(K : ℝ)^2 * c.choose i * c.descFactorial i *
      Real.exp (Real.log 2 * d i) / (M : ℝ)^i := by
  intro w
  rw [L44_aux49]
  have hw : w ≤ 2*Real.exp (Real.log 2*d i) := by
    unfold w
    rw [add_mul, add_assoc, Real.exp_add, mul_comm (2 : ℝ)]
    refine (sub_le_self _ zero_le_one).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact (Real.exp_le_exp.mpr he).trans (le_of_eq (Real.exp_log (by norm_num)))
  have ht := L44_aux53 K c i r hr
  have hs : 0 ≤ ∑ l ∈ Finset.Icc 1 c, (r l : ℝ)*(l.choose i : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hs' := (sq_le_sq₀ hs (by positivity)).mpr ht
  have ha := mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α := ℝ) i.factorial)
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  exact le_of_eq (by ring)
theorem L44_aux55 (c i : ℕ) :
    (c.choose i : ℝ) * c.descFactorial i =
      (c.descFactorial i : ℝ)^2 / i.factorial := by
  apply (eq_div_iff (Nat.cast_pos.mpr (Nat.factorial_pos i) : (0 : ℝ) < _).ne').mpr
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring
set_option maxHeartbeats 500000 in
theorem L44_aux56 (M K c i : ℕ) (hm : 0 < (M : ℝ)) (hi : i < c) :
    let u := fun h : ℕ => 2*(K : ℝ)^2*c.choose h*c.descFactorial h *
      Real.exp (Real.log 2*d h) / (M : ℝ)^h
    u i = u (i+1) * ((M : ℝ)*(i+1) / (((c-i : ℕ) : ℝ)^2 * (2 : ℝ)^i)) := by
  intro u
  have h (l : ℕ) : u l = 2*(K : ℝ)^2*((c.descFactorial l : ℝ)^2/l.factorial) *
      Real.exp (Real.log 2*d l) / (M : ℝ)^l := by
    rw [← L44_aux55]
    unfold u
    ring
  have hd : d (i+1) = d i + i := by
    unfold d
    rw [show (2 : ℕ) = 1+1 by decide,Nat.choose_succ_succ i 1, Nat.cast_add, Nat.choose_one_right,add_comm]
  rw [h i,h (i+1),hd,mul_add,Real.exp_add,mul_comm (Real.log 2) (i : ℝ),
    Real.exp_nat_mul,Real.exp_log (by norm_num),Nat.descFactorial_succ,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_succ,pow_succ (M : ℝ) i]
  have h1 : 0 < ((c-i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  have h2 : 0 < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp
theorem L44_aux57 (M K c i : ℕ) (hm : 0 < (M : ℝ)) :
    2*(K : ℝ)^2*c.choose i*c.descFactorial i *
        Real.exp (Real.log 2*d i) / (M : ℝ)^i ≤
      2*(K : ℝ)^2*((c : ℝ)^2/M)^i * Real.exp (Real.log 2*d i) := by
  have h1 := (Nat.cast_le (α := ℝ)).mpr (Nat.choose_le_pow c i)
  have h2 := (Nat.cast_le (α := ℝ)).mpr (Nat.descFactorial_le_pow c i)
  rw [Nat.cast_pow] at h1 h2
  have h3 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2*(K : ℝ)^2)
  have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (Real.log 2*d i)).le
  rw [div_pow, ← pow_mul, mul_comm 2 i, pow_mul, sq ((c : ℝ)^i)]
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right h5
    (by positivity : 0 ≤ (M : ℝ)^i)).trans (le_of_eq ?_)) <;> ring
theorem L44_aux58 (A : ℕ) (ha : 1 ≤ A) :
    2*d A = (A : ℝ)*((A : ℝ)-1) := by
  have hh : A.descFactorial 2 = 2 * A.choose 2 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 2 = 2 by decide]
  have h : (A.descFactorial 2 : ℝ) = 2*d A := by
    unfold d
    exact_mod_cast hh
  rw [← h, show (2 : ℕ) = 1+1 by decide, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.cast_mul,
      Nat.cast_sub ha, Nat.cast_one, Nat.cast_mul, Nat.cast_one]
  ring
theorem L44_aux59 (M i : ℕ) (hM : 0 < (M : ℝ)) (hi : i ≤ M) :
    (i : ℝ)*Real.log M - (i : ℝ)^2/M ≤ Real.log (M.descFactorial i : ℝ) ∧
    Real.log (M.descFactorial i : ℝ) ≤ (i : ℝ)*Real.log M := by
  have hd : 0 < (M.descFactorial i : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hi)
  constructor
  · have h := (L44_aux24 M i hM hi).trans
      (L44_aux26 M i hM (Nat.cast_le.mpr hi))
    rw [Real.log_div (by positivity) hd.ne', Real.log_pow] at h
    linarith only [h]
  · have h := (Nat.cast_le (α := ℝ)).mpr (Nat.descFactorial_le_pow M i)
    rw [Nat.cast_pow] at h
    have hx := Real.log_le_log hd h
    rw [Real.log_pow] at hx
    exact hx
theorem L44_aux60 (M i : ℕ) (hi : i ≤ M) :
    Real.log (nu M i) = Real.log (M.descFactorial i : ℝ) -
      Real.log (i.factorial : ℝ) - Real.log 2 * d i := by
  have hp : 0 < (M.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have hf : 0 < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  unfold nu
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),Real.log_mul hp.ne'
      (Real.exp_pos _).ne',Real.log_exp,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, Real.log_mul hf.ne' hp.ne']
  ring
theorem L44_aux61 (M i : ℕ) (hM : 0 < (M : ℝ)) (h : 0 < i) (hi : i ≤ M) :
    let x := (i : ℝ)*(Real.log M - Real.log i + 1) - Real.log 2 * d i
    x - ((i : ℝ)^2/M + 1 + Real.log i) ≤ Real.log (nu M i) ∧
      Real.log (nu M i) ≤ x := by
  intro x
  rw [L44_aux60 M i hi]
  obtain ⟨hh,hu⟩ := L44_aux59 M i hM hi
  unfold x
  constructor <;> linarith only [hh,hu,L44_aux47 i h,L44_aux48 i h]
theorem L44_aux62 (hn : 0 < L n) :
    Real.log (2*L n) + Real.log 2 / 2 * g n = Real.log n := by
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold g
  rw [Real.log_mul (by norm_num) hn.ne']
  unfold L
  field_simp
  ring
set_option maxHeartbeats 700000 in
theorem L44_aux63 (h : Sparse n A x)
    (hn : 0 < (n : ℝ)) (ha : 0 < A) (hA : A ≤ n)
    (hs : 19999/10000 * L n ≤ (A : ℝ)) (hb : (A : ℝ) ≤ 2*L n)
    (he : (A : ℝ)^2/n + 1 + Real.log A ≤ (A : ℝ)/10000) :
    188/100 ≤ ((A-1 : ℕ) : ℝ)-g n ∧ ((A-1 : ℕ) : ℝ)-g n ≤ 2386/1000 := by
  have hpos : 0 < (A : ℝ) := Nat.cast_pos.mpr ha
  have hL : 0 < L n := by linarith only [hpos,hb]
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log n = Real.log 2 * L n := by
    unfold L
    rw [mul_div_cancel₀ _ hp.ne']
  have lo := Real.log_le_log hpos hb
  have hup : Real.log (2*L n) - Real.log A ≤ 1/10000 := by
    have ht : 0 < 2*L n := by positivity
    rw [← Real.log_div ht.ne' hpos.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ht hpos)).trans ?_
    have hh : 2*L n / A ≤ 1 + 1/10000 := (div_le_iff₀ hpos).mpr
      (by linarith only [hs,hL])
    linarith only [hh]
  have hi : Real.log (nu n A) = Real.log n * x := by
    rw [h.2.1, powN,Real.rpow_def_of_pos hn,Real.log_exp]
  have hn' : 0 ≤ Real.log n := by rw [hlog]; positivity
  have hlow := mul_le_mul_of_nonneg_left h.2.2.1 hn'
  have hhigh := mul_le_mul_of_nonneg_left h.2.2.2 hn'
  have h1 := mul_le_mul_of_nonneg_left hb hp.le
  have h2 := mul_le_mul_of_nonneg_left hs hp.le
  have hx : (A : ℝ) * Real.log 2 * (252/1000) ≤ Real.log (nu n A) ∧
      Real.log (nu n A) ≤ (A : ℝ) * Real.log 2 * (499/1000) := by
    rw [hi]
    rw [hlog] at hlow hhigh ⊢
    constructor <;> linarith only [hlow,hhigh,h1,h2,mul_pos hp hpos]
  obtain ⟨hu,hw⟩ := L44_aux61 n A hn ha hA
  have hd := congrArg (fun t => Real.log 2 * t) (L44_aux58 A ha)
  have hg := congrArg (fun t => (A : ℝ) * t) (L44_aux62 hL)
  have hl := mul_le_mul_of_nonneg_left lo hpos.le
  have hr := mul_le_mul_of_nonneg_left hup hpos.le
  have ht := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hpos.le
  have ht' := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hpos.le
  rw [Nat.cast_sub ha, Nat.cast_one]
  constructor
  · apply (mul_le_mul_iff_right₀ (mul_pos hpos hp)).mp
    linarith only [hu,hx.2,hd,hg,hl,he,ht,hpos]
  · apply (mul_le_mul_iff_right₀ (mul_pos hpos hp)).mp
    linarith only [hw,hx.1,hd,hg,hr,ht',hpos]
theorem L44_aux64 {x : ℝ} (hx : 0 ≤ x) : x^2/4 ≤ Real.exp x := by
  have h : x/2 ≤ Real.exp (x/2) := by linarith only [Real.add_one_le_exp (x/2)]
  have h2 := mul_le_mul h h (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add, show x/2 + x/2 = x by ring] at h2
  exact le_trans (le_of_eq (by ring)) h2
theorem L44_aux65 (hn : cutoff ≤ n) :
    0 < L n ∧ 10000000*(1+Real.log (L n)) ≤ L n ∧ 4*(L n)^2 ≤ (n : ℝ) := by
  obtain ⟨hl,h⟩ := L44_aux46 hn
  have ht : 10000000*(1+Real.log (L n)) ≤ L n := by
    have hs := L44_aux64 (show 0 ≤ Real.log (L n) by linarith only [h])
    rw [Real.exp_log hl] at hs
    linarith only [h,hs,mul_le_mul_of_nonneg_right h
      (show 0 ≤ Real.log (L n) by linarith only [h])]
  have hu : 1000 ≤ L n := by linarith only [ht,h]
  have he : Real.log n = Real.log 2 * L n := by
    unfold L
    rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hr : 3/10*L n ≤ Real.log n/2 := by
    linarith only [he,hl,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hl.le]
  have hp : 0 < Real.log n := by linarith only [hr,hl]
  have hn0 : 0 < (n : ℝ) := by
    by_cases hn' : n = 0
    · simp [hn'] at hp
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn')
  have hw : 2*L n ≤ Real.exp (Real.log n/2) := by
    refine le_trans ?_ (L44_aux64 (by linarith only [hp] : 0 ≤ Real.log n/2))
    have hs := mul_le_mul hr hr (by positivity) (by linarith)
    linarith only [hs,hl,mul_le_mul_of_nonneg_right hu hl.le]
  have hs := mul_le_mul hw hw (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add, show Real.log n/2 + Real.log n/2 = Real.log n by ring,
    Real.exp_log hn0] at hs
  exact ⟨hl,ht,by linarith only [hs]⟩
theorem L44_aux66 (hn : cutoff ≤ n) (h : Sparse n A x) :
    0 < (n : ℝ) ∧ 1 ≤ A ∧ A ≤ n ∧ 19999/10000 * L n ≤ (A : ℝ) ∧
    (A : ℝ) ≤ 2*L n ∧ 188/100 ≤ ((A-1 : ℕ) : ℝ)-g n ∧
    ((A-1 : ℕ) : ℝ)-g n ≤ 2386/1000 := by
  obtain ⟨hL,hℓ,hN⟩ := L44_aux65 hn
  have hll := (L44_aux46 hn).2
  have hl : 1000 ≤ L n := by linarith only [hℓ,hll]
  have hl' := mul_le_mul_of_nonneg_right hl hL.le
  have hn0 : 0 < (n : ℝ) := by linarith only [hN,hl',hl]
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : 5 ≤ 2*Real.log (L n)/Real.log 2 ∧
      2*Real.log (L n)/Real.log 2 ≤ 3*Real.log (L n) := by
    rw [le_div_iff₀ ha, div_le_iff₀ ha]
    have hs := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (show 0 ≤ Real.log (L n) by linarith only [hll])
    constructor <;> linarith only [hll,Real.log_two_lt_d9,hs]
  have hv := abs_le.mp h.1
  unfold g at hv
  have hs : 19999/10000 * L n ≤ (A : ℝ) := by linarith only [hℓ,hll,hh.2,hv.1]
  have hb : (A : ℝ) ≤ 2*L n := by linarith only [hh.1,hv.2]
  have hA : 0 < (A : ℝ) := by linarith only [hL,hs]
  have h1 : 0 < A := Nat.cast_pos.mp hA
  have h2 : A ≤ n := (Nat.cast_le (α := ℝ)).mp (by linarith only [hN,hl',hl,hb])
  refine ⟨hn0,h1,h2,hs,hb,L44_aux63 h hn0 h1 h2 hs hb ?_⟩
  have h3 : (A : ℝ)^2/n ≤ 1 := by
    apply (div_le_iff₀ hn0).mpr
    linarith only [hN,mul_le_mul hb hb hA.le (by positivity)]
  have h4 := Real.log_le_log hA hb
  rw [Real.log_mul (by norm_num) hL.ne'] at h4
  linarith only [h3,h4,hℓ,hll,hs,Real.log_two_lt_d9]
theorem L44_aux67 (hn : cutoff ≤ n) (h : Sparse n A x) :
    1 ≤ nu n A ∧ 1000*(L n)^4 * nu n A ≤ n := by
  obtain ⟨hL,hℓ,hN⟩ := L44_aux65 hn
  have hll := (L44_aux46 hn).2
  have hl : 1000 ≤ L n := by linarith only [hℓ,hll]
  have hl' := mul_le_mul_of_nonneg_right hl hL.le
  have hn0 : 0 < (n : ℝ) := by linarith only [hN,hl',hl]
  have he : Real.log n = Real.log 2 * L n := by
    unfold L
    rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hlog : L n/2 ≤ Real.log n := by
    linarith only [he,hl,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hL.le]
  have hpos : 0 < Real.log n := by linarith
  rw [h.2.1,powN,Real.rpow_def_of_pos hn0]
  have hμ : 1 ≤ Real.exp (Real.log n*x) := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact mul_nonneg hpos.le (by linarith only [h.2.2.1])
  refine ⟨hμ, ?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ (L n)^4)) (Real.exp_pos _).le).trans ?_
  have eq : L n * (L n)^4 = (L n)^5 := by ring
  rw [eq, ← Real.exp_log (pow_pos hL 5), Real.log_pow, ← Real.exp_add]
  exact (Real.exp_le_exp.mpr (show (↑(5 : ℕ) : ℝ)*Real.log (L n) + Real.log n*x ≤ Real.log n by
    norm_num
    linarith only [hℓ,hll,hlog,mul_le_mul_of_nonneg_left h.2.2.2 hpos.le])).trans
      (le_of_eq (Real.exp_log hn0))
theorem L44_aux68 (hn : cutoff ≤ n) :
    1000 ≤ L n ∧ 10 ≤ Real.sqrt (L n) ∧ Real.sqrt (L n) ≤ L n := by
  obtain ⟨hL,hℓ,_⟩ := L44_aux65 hn
  have hll := (L44_aux46 hn).2
  have hl : 1000 ≤ L n := by linarith only [hℓ,hll]
  have e := Real.sq_sqrt hL.le
  have hs : 10 ≤ Real.sqrt (L n) := by
    by_contra! h
    have h0 := Real.sqrt_nonneg (L n)
    linarith only [e,hl,mul_le_mul h.le h.le h0 (by norm_num : (0 : ℝ) ≤ 10)]
  have h0 := Real.sqrt_nonneg (L n)
  exact ⟨hl,hs,by linarith only [hs,e,mul_le_mul_of_nonneg_right hs h0]⟩
theorem L44_aux69 (L N μ A j p k : ℝ) (hl : 1000 ≤ L) (hm : 1 ≤ μ)
    (hb : 1000*L^4*μ ≤ N) (ha' : A ≤ 2*L)
    (hj : 0 ≤ j) (hj' : j ≤ 2*μ)
    (_hp : 0 ≤ p) (hp' : p ≤ 3*L) (hk : 0 ≤ k) (hn : k*p = N) :
    85*N ≤ 100*(N-A*j) ∧
    N ≤ 4*L*(k-1-j) ∧ 20*L^2*μ ≤ k-1-j := by
  have hL : 0 < L := by linarith
  have hμ : 0 < μ := by linarith
  have h1 := mul_le_mul_of_nonneg_right hl (show 0 ≤ L^3*μ by positivity)
  have h2 := mul_le_mul_of_nonneg_right hl (show 0 ≤ L^2*μ by positivity)
  have h3 := mul_le_mul_of_nonneg_right hl (show 0 ≤ L*μ by positivity)
  have h4 := mul_le_mul_of_nonneg_left hm hL.le
  have h5 := mul_le_mul_of_nonneg_left hj' hL.le
  have h6 := mul_le_mul_of_nonneg_left hp' hk
  have h7 := mul_le_mul ha' hj' hj (by positivity)
  refine ⟨?_,?_,?_⟩
  · linarith only [h7,h1,h2,h3,h4,hL,hb]
  · linarith only [h1,h2,h3,h4,h5,h6,hL,hb,hn]
  · apply (mul_le_mul_iff_right₀ hL).mp
    linarith only [h1,h2,h3,h4,h5,h6,hL,hb,hn]
theorem L44_aux70 (L μ A j p m K s : ℝ)
    (hl : 1000 ≤ L) (hm : 1 ≤ μ)
    (hj : 0 ≤ j) (hj' : j ≤ 2*μ)
    (hp : 0 ≤ p) (hp' : p ≤ 3*L)
    (hs : 10 ≤ s) (hs' : s ≤ L)
    (hA : |p-A| ≤ 6) (hk : 20*L^2*μ ≤ K)
    (hn : (m-p)*K = p+(p-A)*j) :
    |m-p| ≤ 1/s := by
  have hL : 0 < L := by linarith
  have hμ : 0 < μ := by linarith
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hk
  have h1 := mul_le_mul_of_nonneg_left hm hL.le
  have h2 := mul_le_mul_of_nonneg_right hl hμ.le
  have h3 := mul_le_mul_of_nonneg_right (abs_le.mp hA).2 hj
  have h4 := mul_le_mul_of_nonneg_right (abs_le.mp hA).1 hj
  have h5 : |m-p| * K ≤ 20*L*μ := by
    rw [← abs_of_nonneg hK.le, ← abs_mul, hn, abs_le]
    constructor <;> linarith only [h1,h2,h3,h4,hμ,hj',hp,hp']
  have h6 : 20*L*μ*s ≤ K := by
    linarith only [hk,mul_le_mul_of_nonneg_left hs' (show 0 ≤ L*μ by positivity)]
  apply (le_div_iff₀ (by linarith : 0 < s)).mpr
  apply (mul_le_mul_iff_left₀ hK).mp
  linarith only [h6,mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ s)]
set_option maxHeartbeats 1500000 in
theorem L44_aux71 (hn : cutoff ≤ n) (h : Sparse n A x) (u : ThinSetup n A k H j r) :
    Params n (n-A*j) (k-j) (A-1) ∧ 0 < ((n-A*j : ℕ) : ℝ) ∧
      ((A-1 : ℕ) : ℝ) < 3*L n ∧
      |((n-A*j : ℕ) : ℝ)/((k-j : ℕ) : ℝ)-g n| ≤ 2/Real.sqrt (L n) ∧
      (n : ℝ) ≤ 4*L n*((k-j : ℕ) : ℝ) := by
  obtain ⟨hn0,hA,_,_,ha,hlow,hup⟩ := L44_aux66 hn h
  obtain ⟨hl,hs,hs'⟩ := L44_aux68 hn
  obtain ⟨hμ,hb⟩ := L44_aux67 hn h
  have hL : 0 < L n := by linarith
  have hμ' : 0 < nu n A := by linarith
  have hj : (j : ℝ) ≤ 2*nu n A := by
    have h' := Finset.mem_range.mp (Finset.mem_filter.mp u.hj).1
    exact (Nat.cast_le.mpr (show j ≤ H.card by omega)).trans u.ht.1.1
  let p := (n : ℝ)/((k : ℝ)+1)
  have hp : 0 ≤ p := by unfold p; positivity
  have ht : |p-g n| ≤ 1/Real.sqrt (L n) := by
    have ht := u.hk.2.2
    rw [Nat.cast_add,Nat.cast_one] at ht
    exact ht
  have hs0 : 0 < Real.sqrt (L n) := by linarith
  have hs1 : 1/Real.sqrt (L n) ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) hs
  have htp := abs_le.mp (ht.trans hs1)
  have hA' := abs_le.mp h.1
  have hpa : |p-A| ≤ 6 := by rw [abs_le]; constructor <;> linarith
  have hp' : p ≤ 3*L n := by linarith only [htp.2,hA'.1,ha,hl]
  have he : ((k : ℝ)+1)*p = n := mul_div_cancel₀ _ (by positivity)
  obtain ⟨h1,h2,h3⟩ := L44_aux69 (L n) n (nu n A) A j p ((k : ℝ)+1) hl hμ hb ha
    (Nat.cast_nonneg _) hj hp hp' (by positivity) he
  have h4 : A*j ≤ n := by
    have hv : (A : ℝ)*j ≤ n := by linarith only [h1,hn0]
    exact_mod_cast hv
  have h5 : (j : ℝ) < k := by
    have ht' : 0 < 20*(L n)^2*nu n A := by positivity
    linarith only [h3,ht']
  have h6 : j < k := Nat.cast_lt.mp h5
  have hm : ((n-A*j : ℕ) : ℝ) = n-(A : ℝ)*j := by rw [Nat.cast_sub h4,Nat.cast_mul]
  have hk : ((k-j : ℕ) : ℝ) = (k : ℝ)-j := Nat.cast_sub h6.le
  have hc : ((A-1 : ℕ) : ℝ) < 3*L n := by
    rw [Nat.cast_sub hA,Nat.cast_one]
    linarith only [ha,hl]
  have hr : |((n-A*j : ℕ) : ℝ)/((k-j : ℕ) : ℝ)-g n| ≤ 2/Real.sqrt (L n) := by
    let m := ((n-A*j : ℕ) : ℝ)/((k-j : ℕ) : ℝ)
    have eq : (m-p)*((k : ℝ)-j) = p+(p-A)*j := by
      unfold m
      rw [hm,hk,sub_mul,div_mul_cancel₀ _ (by linarith : (k : ℝ)-j ≠ 0)]
      linarith only [he]
    have hm' := L44_aux70 (L n) (nu n A) A j p m ((k : ℝ)-j) (Real.sqrt (L n))
      hl hμ (Nat.cast_nonneg _) hj hp hp' hs hs' hpa (by linarith only [h3]) eq
    refine le_trans (abs_sub_le m p (g n)) ?_
    refine (add_le_add hm' ht).trans (le_of_eq (by ring))
  have ht' : |((n-A*j : ℕ) : ℝ)/((k-j : ℕ) : ℝ)-g n| ≤ 2/10 := by
    refine hr.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs)
  have ht'' := abs_le.mp ht'
  refine ⟨⟨?_,by omega,by omega,ht'.trans (by norm_num),?_,?_⟩,?_,hc,hr,?_⟩
  · have eq : 85*(n : ℝ) ≤ 100*((n-A*j : ℕ) : ℝ) := by rw [hm]; exact h1
    exact_mod_cast eq
  · linarith only [ht''.2,hlow]
  · linarith only [ht''.1,hup]
  · rw [hm]; linarith only [h1,hn0]
  · rw [hk]; linarith only [h2]
theorem L44_aux72 (c : ℕ) (f : ℕ → ℝ) (B : ℝ)
    (h : ∀ i ≤ c, f i ≤ B/((c : ℝ)+1)) :
    (∑ i ∈ Finset.range (c+1), f i) ≤ B := by
  have hh : ∀ i ∈ Finset.range (c+1), f i ≤ B/((c : ℝ)+1) :=
    fun i hi => h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    mul_div_cancel₀ _ (by positivity)]
theorem L44_aux73 (c : ℕ) (hc : 3 ≤ c) (W : ℕ → ℝ) (u v η : ℝ)
    (he : 0 ≤ η)
    (h₂ : W 2 ≤ u+η/3) (ht : W c ≤ v+η/3)
    (hmid : ∀ i ≤ c, i ≠ 2 → i ≠ c → W i ≤ η/3/((c : ℝ)+1)) :
    (∑ i ∈ Finset.range (c+1), W i) ≤ u+v+η := by
  let C := fun i => W i - (if i = 2 then W 2 else 0) - (if i = c then W c else 0)
  have hul (i : ℕ) (hi : i ≤ c) : C i ≤ η/3/((c : ℝ)+1) := by
    have hn : 0 ≤ η/3/((c : ℝ)+1) := by positivity
    by_cases h : i = 2
    · subst i
      simpa [C,show (2 : ℕ) ≠ c by omega] using hn
    by_cases h' : i = c
    · subst i
      simpa [C,h] using hn
    simpa [C,h,h'] using hmid i hi h h'
  have hs := L44_aux72 c C (η/3) hul
  have h2 : 2 ∈ Finset.range (c+1) := Finset.mem_range.mpr (by omega)
  have ht' : c ∈ Finset.range (c+1) := Finset.mem_range.mpr (by omega)
  unfold C at hs
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hs
  have hs' (j : ℕ) (hj : j ∈ Finset.range (c+1)) :
      (∑ i ∈ Finset.range (c+1), if i = j then W j else 0) = W j := by simp [hj]
  rw [hs' 2 h2,hs' c ht'] at hs
  linarith only [hs,h₂,ht]
theorem L44_aux74 (c : ℕ) (W : ℕ → ℝ) (D η X : ℝ)
    (hb : (∑ i ∈ Finset.range (c+1), W i) ≤ D+η)
    (hw : ∀ i, 0 ≤ W i)
    (hx : (D+η)*Real.exp (3/1000000*c) ≤ X) :
    (∑ i ∈ Finset.range (c+1), W i * Real.exp (3/1000000 * i)) ≤ X := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans hx)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hh : (i : ℝ) ≤ c := Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hh (by norm_num))) (hw i)
set_option maxHeartbeats 800000 in
theorem L44_aux75 (L a b s c i g : ℝ)
    (hl : 10 ≤ s) (ha : 0 ≤ a) (ha' : a ≤ 1) (_hi : 0 ≤ i)
    (hc : i ≤ c) (hc' : g ≤ c) (hb : b ≤ s+2)
    (hg : a*L = a*g/2+s+a) :
    a + a*L + b + 2*(c-i)*b + 1+b + i*(s+a) - i +
      a*(i*(i-1)/2) - i*(a*L) + 1 ≤
      -i + a/2*i*(i-g) + 32*s*(c-i+1) := by
  have hg' := congrArg (fun x => i*x) hg
  have h1 := mul_le_mul_of_nonneg_left hc' ha
  have h2 := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hc)
  have h3 := mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hc)
  have h4 := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hc)
  linarith only [hg',hg,h1,h2,h3,h4,hl,hb,ha',hc]
set_option maxHeartbeats 1400000 in
theorem L44_aux76 (M K c i : ℕ)
    (hk : 0 < K) (hkn : K ≤ n)
    (hM : 0 < (M : ℝ)) (_hn : 0 < (n : ℝ))
    (hc : (c : ℝ) ≤ 2*L n) (hc' : g n ≤ c)
    (hl : 10 ≤ Real.log (L n)) (hL : 0 < L n)
    (hi : 1 ≤ i) (hic : i ≤ c)
    (he : (i : ℝ)*(Real.log n - Real.log M) ≤ 1) :
    let V := 2*(K : ℝ)^2*c.choose i*c.descFactorial i *
      Real.exp (Real.log 2*d i) / (M : ℝ)^i
    let T := -(i : ℝ)+Real.log 2/2*i*(i-g n) +
      32*Real.log (L n)*(c-(i : ℝ)+1)
    V * Real.exp (-T) ≤ (K : ℝ)/((c : ℝ)+1) := by
  intro V T
  have hp : 0 < (K : ℝ) := Nat.cast_pos.mpr hk
  have hi' : 0 < (i : ℝ) := Nat.cast_pos.mpr hi
  have hic' : (i : ℝ) ≤ c := Nat.cast_le.mpr hic
  have hc0 : 0 < (c : ℝ) := hi'.trans_le hic'
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha' : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hf : 0 < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hci : 0 < (c.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hic)
  have hpow : (c.choose i : ℝ) ≤ (c : ℝ)^(c-i) := by
    have hs := (Nat.cast_le (α := ℝ)).mpr (Nat.choose_le_pow c (c-i))
    rw [Nat.choose_symm hic, Nat.cast_pow] at hs
    exact hs
  have hlog := Real.log_le_log hci hpow
  rw [Real.log_pow,Nat.cast_sub hic] at hlog
  have hb : Real.log (c+1 : ℝ) ≤ Real.log (L n) + 2 := by
    have h1 : 1 ≤ L n := by
      linarith only [hl,Real.log_le_sub_one_of_pos hL]
    have hh := Real.log_le_log (show 0 < (c : ℝ)+1 by positivity)
      (show (c : ℝ)+1 ≤ 2*(2*L n) by linarith)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) hL.ne'] at hh
    linarith only [hh,ha']
  have hlog' := Real.log_le_log hc0 (show (c : ℝ) ≤ c+1 by linarith)
  have hbi := Real.log_le_log hi' (hic'.trans hc)
  rw [Real.log_mul (by norm_num) hL.ne'] at hbi
  have hh : Real.log 2 * L n = Real.log n := by
    unfold L
    rw [mul_div_cancel₀ _ ha.ne']
  have hx : Real.log 2 * L n =
      Real.log 2 * g n/2 + Real.log (L n) + Real.log 2 := by
    have eq := L44_aux62 hL
    rw [Real.log_mul (by norm_num) hL.ne'] at eq
    linarith only [eq,hh]
  have hcost := L44_aux75 (L n) (Real.log 2) (Real.log (c+1 : ℝ)) (Real.log (L n))
    c i (g n) hl ha.le ha' hi'.le hic' hc' hb hx
  have hlogK := Real.log_le_log hp (Nat.cast_le.mpr hkn)
  have hf' := L44_aux47 i hi
  have h₁ := mul_le_mul_of_nonneg_left hlog' (sub_nonneg.mpr hic')
  have h₂ := mul_le_mul_of_nonneg_left hbi hi'.le
  have h₃ := congrArg (fun x => Real.log 2*x) (L44_aux58 i hi)
  have h₄ := congrArg (fun x => (i : ℝ)*x) hh
  apply (le_div_iff₀ (by positivity : 0 < (c : ℝ)+1)).mpr
  refine (le_of_eq (Real.exp_log (show 0 < V * Real.exp (-T) * (c+1) by
    unfold V
    have hd : 0 < (c.descFactorial i : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hic)
    positivity)).symm).trans ?_
  refine (Real.exp_le_exp.mpr ?_).trans (le_of_eq (Real.exp_log hp))
  unfold V
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow (M : ℝ) i,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Nat.cast_ofNat]
  unfold T
  linarith only [hcost,hlogK,hlog,h₁,h₂,h₃,h₄,hh, (Real.log_le_log hi' hic').trans hlog',he,hf']
theorem L44_aux77 (hn : cutoff ≤ n) (h : Sparse n A x)
    (T : ℕ) (_ht : T ≤ n) (hs : (n : ℝ)-T ≤ 2*A*nu n A) :
    0 < (T : ℝ) ∧ (A : ℝ)^2 ≤ T ∧
      (A : ℝ)*(Real.log n - Real.log T) ≤ 1 := by
  obtain ⟨hn0,_,_,_,ha,_,_⟩ := L44_aux66 hn h
  obtain ⟨hμ,hb⟩ := L44_aux67 hn h
  have hl := (L44_aux68 hn).1
  have hL : 0 < L n := by linarith
  have hm : 0 < nu n A := by linarith
  have h0 := mul_le_mul_of_nonneg_right hl (show 0 ≤ (L n)^3*nu n A by positivity)
  have h1 := mul_le_mul_of_nonneg_right hl (show 0 ≤ (L n)^2*nu n A by positivity)
  have h2 := mul_le_mul_of_nonneg_right hl (show 0 ≤ L n*nu n A by positivity)
  have h3 := mul_le_mul_of_nonneg_right ha hm.le
  have h4 := mul_le_mul_of_nonneg_left hμ (sq_nonneg (L n))
  have h5 := mul_le_mul ha ha (Nat.cast_nonneg _) (by positivity)
  have h6 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) A)
  have h7 := mul_le_mul_of_nonneg_right h5 hm.le
  have h8 := mul_le_mul_of_nonneg_right hl hL.le
  have hh : 0 < (T : ℝ) := by linarith only [hs,hl,h0,h1,h2,h3,h4,h8,hb]
  refine ⟨hh,by linarith only [hs,hl,h0,h1,h2,h3,h4,h5,h8,hb],?_⟩
  rw [← Real.log_div hn0.ne' hh.ne']
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hn0 hh))
    (Nat.cast_nonneg _)).trans ?_
  apply (mul_le_mul_iff_left₀ hh).mp
  rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hh.ne']
  linarith only [hs,hl,h0,h1,h2,h3,h4,h5,h6,h7,h8,hb]
theorem L44_aux78 (hn : cutoff ≤ n) (h : Sparse n A x)
    (T : ℕ) (ht : T ≤ n) (hs : (n : ℝ)-T ≤ 2*A*nu n A) :
    let c := A-1
    0 < nu T c ∧
    (nu n A)*n/(L n)^3 ≤ nu T c ∧ (n : ℝ)^2/(L n)^3 ≤ pwr c := by
  intro c
  obtain ⟨hn0,hA,han,_,_,hc,_⟩ := L44_aux66 hn h
  obtain ⟨ht0,he,hm⟩ := L44_aux77 hn h T ht hs
  have hL := (L44_aux46 hn).1
  have hl := (L44_aux46 hn).2
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha' := Real.log_two_lt_d9
  have h1 : 1 ≤ (A : ℝ) := Nat.one_le_cast.mpr hA
  have h2 : (c : ℝ) + 1 = A := by
    unfold c
    rw [Nat.cast_sub hA,Nat.cast_one]
    ring
  have h3 : (c : ℝ) ≤ A := by linarith only [h2]
  have h4 : (c : ℝ) ≤ T := by
    linarith only [he,h3,mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) A),sq (A : ℝ)]
  have ht' : c ≤ T := Nat.cast_le.mp h4
  have h5 : 0 < nu T c := by
    have := Nat.choose_pos ht'
    unfold nu
    positivity
  have hx : 2*Real.log n-2*Real.log (L n)-2*Real.log 2 ≤ Real.log 2*(c : ℝ) := by
    have hh := L44_aux62 hL
    rw [Real.log_mul (by norm_num) hL.ne'] at hh
    have hcg : g n ≤ c := by change 188/100 ≤ (c : ℝ)-g n at hc; linarith only [hc]
    linarith only [hh,mul_le_mul_of_nonneg_left hcg ha.le]
  refine ⟨h5,?_,?_⟩
  · have h6 : 0 < nu n A := lt_of_lt_of_le zero_lt_one (L44_aux67 hn h).1
    have h7 : 0 < (A : ℝ) := lt_of_lt_of_le zero_lt_one h1
    have h8 : (T : ℝ) ≤ n := Nat.cast_le.mpr ht
    have h9 := Real.log_le_log ht0 h8
    have h10 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr h9)
    have h11 := mul_le_mul h3 h3 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h12 : (c : ℝ)^2/T ≤ 1 := (div_le_iff₀ ht0).mpr (by linarith only [h11,he])
    have hd : d A = d c + c := by
      have heq : A = c+1 := by unfold c; omega
      rw [heq]
      unfold d
      rw [show (2 : ℕ) = 1+1 by decide, Nat.choose_succ_succ c 1,
        Nat.cast_add, Nat.choose_one_right, add_comm]
    have hf : Real.log (A.factorial : ℝ) =
        Real.log A + Real.log (c.factorial : ℝ) := by
      have heq : A = c+1 := by unfold c; omega
      rw [heq,Nat.factorial_succ,Nat.cast_mul,Real.log_mul
        (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos c) : (0 : ℝ) < _).ne']
    refine (le_of_eq (Real.exp_log (by positivity :
      0 < nu n A * n / (L n)^3)).symm).trans ?_
    refine (Real.exp_le_exp.mpr ?_).trans (le_of_eq (Real.exp_log h5))
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul h6.ne' hn0.ne',Real.log_pow,
      Nat.cast_ofNat,L44_aux60 n A han,L44_aux60 T c ht',hd,hf]
    have h13 := congrArg (fun x => x*Real.log n) h2
    linarith only [h13,Real.log_nonneg h1,(L44_aux59 n A hn0 han).2,
      (L44_aux59 T c ht0 ht').1,h12,h10,hx,hm,hl,ha']
  · refine (le_of_eq (Real.exp_log (by positivity :
      0 < (n : ℝ)^2/(L n)^3)).symm).trans ?_
    unfold pwr
    refine (Real.exp_le_exp.mpr ?_).trans (le_of_eq (Real.exp_log (by positivity)))
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
    norm_num
    linarith only [hx,ha',hl]
theorem L44_aux79 (hn : cutoff ≤ n) (h : Sparse n A x) (u : ThinSetup n A k H j r) :
    let c := A-1
    let M := n-A*j
    let R := (leftV H).card
    0 < nu M c ∧ 0 < nu R c ∧
    (nu n A)*n/(L n)^3 ≤ nu M c ∧
    (nu n A)*n/(L n)^3 ≤ nu R c ∧
    (n : ℝ)^2/(L n)^3 ≤ pwr c ∧
    (A : ℝ)*(Real.log n-Real.log M) ≤ 1 := by
  intro c M R
  have hh : (unionV H).card ≤ H.card * A := by
    unfold unionV
    refine Finset.card_biUnion_le.trans ?_
    rw [← Nat.cast_id (n := H.card), ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro U hU
    exact (u.ht.1.2.1 U hU).1.le
  have hv : (unionV H).card ≤ n := by
    have := Finset.card_le_card (Finset.subset_univ (unionV H))
    simpa using this
  have hr : R = n - (unionV H).card := by
    unfold R leftV
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hj : j ≤ H.card := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp u.hj).1
    omega
  have hj' : (j : ℝ) ≤ 2*nu n A := (Nat.cast_le.mpr hj).trans u.ht.1.1
  have hR : (n : ℝ)-R ≤ 2*A*nu n A := by
    rw [hr, Nat.cast_sub hv]
    have he := (Nat.cast_le (α := ℝ)).mpr hh
    rw [Nat.cast_mul] at he
    linarith only [he,mul_le_mul_of_nonneg_right u.ht.1.1 (Nat.cast_nonneg (α := ℝ) A)]
  have hM : (n : ℝ)-M ≤ 2*A*nu n A := by
    have hh : n ≤ M+A*j := by unfold M; omega
    have he := (Nat.cast_le (α := ℝ)).mpr hh
    rw [Nat.cast_add,Nat.cast_mul] at he
    linarith only [he,mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg (α := ℝ) A)]
  obtain ⟨hm0,hm,hp⟩ := L44_aux78 hn h M (by unfold M; omega) hM
  obtain ⟨hr0,hl,_⟩ := L44_aux78 hn h R (by omega) hR
  exact ⟨hm0,hr0,hm,hl,hp,(L44_aux77 hn h M (by unfold M; omega) hM).2.2⟩
theorem L44_aux80 (hn : cutoff ≤ n) :
    0 < (n : ℝ) ∧ 0 < Real.log n ∧ L n/2 ≤ Real.log n ∧
      Real.log n ≤ L n ∧ (1000000000 : ℝ)*(1+Real.log (L n)) ≤ L n := by
  obtain ⟨hL,hℓ⟩ := L44_aux46 hn
  have he : Real.log n = Real.log 2 * L n := by
    unfold L
    rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have ha := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hL.le
  have hb := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hL.le
  have hp : 0 < Real.log n := by linarith only [he,ha,hL]
  have hx : 0 < (n : ℝ) := by
    by_cases h : n = 0
    · simp [h] at hp
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  refine ⟨hx,hp,by linarith only [he,ha,hL],by linarith only [he,hb,hL],?_⟩
  have hs := L44_aux64 (show 0 ≤ Real.log (L n) by linarith)
  rw [Real.exp_log hL] at hs
  linarith only [hs,hℓ,mul_le_mul_of_nonneg_right hℓ
    (show 0 ≤ Real.log (L n) by linarith)]
theorem L44_aux81 (hn : cutoff ≤ n) (z v t : ℝ) (hz : 0 < z)
    (h : Real.log z ≤ Real.log n * v + 1000*(1+Real.log (L n)) + (L n)/100000)
    (ht : v + 1/10000 ≤ t) :
    z ≤ powN n t := by
  obtain ⟨hn0,hln,hl,_,he⟩ := L44_aux80 hn
  have hL := (L44_aux46 hn).1
  unfold powN
  rw [Real.rpow_def_of_pos hn0, ← Real.log_le_iff_le_exp hz]
  linarith only [h,hL,hl,he,mul_le_mul_of_nonneg_left ht hln.le]
set_option maxHeartbeats 800000 in
theorem L44_aux82 (a L s N z Y : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hN : N = a*L)
    (hn : 0 < N) (hl : 1000 ≤ s) (hh : 1000000000*(1+s) ≤ L)
    (hN' : L/2 ≤ N) (hz : 2 ≤ z) (hz' : 2*z ≤ 3*L)
    (hy : Y ≤ a + 2*N + z*(3*a+2*s-N) + a*(z*(z-1)/2) + 1000001*z) :
    Y ≤ N*(1/1000) ∧ (3 ≤ z → Y ≤ N*(-99/100)) := by
  have small : 4*a+2*s+1000001 ≤ N/10000 := by linarith only [ha',hl,hh,hN']
  have h1 := mul_le_mul_of_nonneg_left small (show 0 ≤ z by linarith)
  have h2 := mul_le_mul_of_nonneg_right hz hn.le
  have h3 : a ≤ N/10000 := by linarith only [ha',hl,hh,hN']
  have hu (b : ℝ) (hb : b ≤ z) :
      a*(z*(z-b)) ≤ 3/2*(z-b)*N := by
    have h := mul_le_mul_of_nonneg_right hz' (sub_nonneg.mpr hb)
    have t := mul_le_mul_of_nonneg_left h ha
    have e := congrArg (fun x => (z-b)*x) hN
    linarith only [t,e]
  constructor
  · have h := hu 2 hz
    linarith only [hy,h,h1,h2,h3,hn,mul_nonneg ha (show 0 ≤ z by linarith)]
  intro he
  have h := hu 3 he
  have h4 := mul_le_mul_of_nonneg_right he hn.le
  linarith only [hy,h,h1,h3,h4,hn]
set_option maxHeartbeats 900000 in
theorem L44_aux83 (hn : cutoff ≤ n) (M K c i : ℕ)
    (hm : (n : ℝ) ≤ 2*M) (hk : K ≤ n) (hK : 0 < K)
    (hc : (c : ℝ) ≤ 2*L n) (hc' : 0 < c)
    (hi : 2 ≤ i) (hi' : 2*(i : ℝ) ≤ 3*L n) :
    let V := 2*(K : ℝ)^2*c.choose i*c.descFactorial i *
      Real.exp (Real.log 2*d i) / (M : ℝ)^i
    V * Real.exp (1000001*i) ≤ powN n (1/1000) ∧
      (3 ≤ i → V ≤ powN n (-99/100)) := by
  intro V
  obtain ⟨hn0,hln,hl,_,hs⟩ := L44_aux80 hn
  obtain ⟨hL,hℓ⟩ := L44_aux46 hn
  have ha := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hM : 0 < (M : ℝ) := by linarith
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hc0 : 0 < (c : ℝ) := Nat.cast_pos.mpr hc'
  have hnl : Real.log n = Real.log 2 * L n := by
    unfold L
    rw [mul_div_cancel₀ _ ha.ne']
  let U := 2*(K : ℝ)^2*((c : ℝ)^2/M)^i * Real.exp (Real.log 2*d i)
  have e0 : V ≤ U := L44_aux57 M K c i hM
  have hU : 0 < U := by unfold U; positivity
  have e : 1 ≤ Real.exp (1000001*i) := by rw [← Real.exp_zero,Real.exp_le_exp]; positivity
  have hh : Real.log (U*Real.exp (1000001*i)) ≤
      Real.log 2 + 2*Real.log n +
        i*(3*Real.log 2+2*Real.log (L n)-Real.log n) +
        Real.log 2*((i : ℝ)*(i-1)/2) + 1000001*i := by
    have h₁ := Real.log_le_log hK' (Nat.cast_le.mpr hk)
    have h₂ := Real.log_le_log hc0 hc
    rw [Real.log_mul (by norm_num) hL.ne'] at h₂
    have h₃ := Real.log_le_log hn0 hm
    rw [Real.log_mul (by norm_num) hM.ne'] at h₃
    have h₄ := congrArg (fun x => Real.log 2*x) (L44_aux58 i (by omega))
    unfold U
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_div (by positivity) hM.ne', Real.log_pow, Nat.cast_ofNat]
    linarith only [h₁,h₄,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) i),
      mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) i)]
  obtain ⟨h₁,h₂⟩ := L44_aux82 (Real.log 2) (L n) (Real.log (L n)) (Real.log n)
    i _ ha.le (by linarith only [Real.log_two_lt_d9]) hnl hln
    (by linarith only [hℓ]) hs hl (by exact_mod_cast hi) hi' hh
  have hx : 0 < U * Real.exp (1000001*i) := by positivity
  constructor
  · unfold powN
    rw [Real.rpow_def_of_pos hn0]
    exact (mul_le_mul_of_nonneg_right e0 (Real.exp_pos _).le).trans
      ((Real.log_le_iff_le_exp hx).mp h₁)
  intro h
  unfold powN
  rw [Real.rpow_def_of_pos hn0]
  have huv : U ≤ U * Real.exp (1000001*i) := by
    simpa using mul_le_mul_of_nonneg_left e hU.le
  exact e0.trans (huv.trans ((Real.log_le_iff_le_exp hx).mp (h₂ (by exact_mod_cast h))))
theorem L44_aux84 (hn : cutoff ≤ n) (m : ℕ) (s t : ℝ)
    (hm : m ≤ 1000) (ht : s+1/10000 ≤ t) :
    (L n)^m * Real.exp (Real.log n*s) ≤ powN n t := by
  obtain ⟨hl,hℓ⟩ := L44_aux46 hn
  apply L44_aux81 hn _ s t (by positivity) _ ht
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
  have h : (m : ℝ) ≤ 1000 := by exact_mod_cast hm
  linarith only [hl,hℓ,mul_le_mul_of_nonneg_right h
    (by linarith only [hℓ] : 0 ≤ Real.log (L n))]
theorem L44_aux85 (hn : cutoff ≤ n) (h : Sparse n A x) (M K c : ℕ)
    (hM : 0 < (M : ℝ)) (hk : K ≤ n) (hc : c ≤ M) (hc' : 0 < c)
    (hV : nu n A*n/(L n)^3 ≤ nu M c) :
    2*(K : ℝ)^2*c.choose c*c.descFactorial c *
      Real.exp (Real.log 2*d c) / (M : ℝ)^c ≤
      2*(L n)^3 * Real.exp (Real.log n*(1-x)) := by
  have hl := (L44_aux46 hn).1
  have hn0 := (L44_aux80 hn).1
  have hμ : 0 < nu n A := lt_of_lt_of_le zero_lt_one (L44_aux67 hn h).1
  obtain ⟨hpos,hu⟩ := L44_aux51 c M hc hc'
  have hu' := (le_div_iff₀ hpos).mpr hu
  have he := hu'.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) hV)
  have hk' : (K : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hsq := (sq_le_sq₀ (Nat.cast_nonneg _) hn0.le).mpr hk'
  rw [Nat.descFactorial_self]
  simp only [Nat.choose_self,Nat.cast_one,mul_one]
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 by norm_num)) he
    (by positivity) (by positivity)
  refine le_trans (le_of_eq (by ring)) (ht.trans (le_of_eq ?_))
  rw [mul_sub, mul_one, Real.exp_sub, Real.exp_log hn0]
  have hex : Real.exp (Real.log n*x) = nu n A := by
    rw [h.2.1,powN,Real.rpow_def_of_pos hn0]
  rw [hex]
  field_simp
theorem L44_aux86 (hn : cutoff ≤ n) (M i : ℕ) (hc : i < A)
    (hm : M ≤ n) (ha : (A : ℝ) ≤ 2*L n)
    (hi : 3*L n ≤ 2*(i : ℝ)) :
    (M : ℝ)*(i+1) / (((A-i : ℕ) : ℝ)^2 * (2 : ℝ)^i) ≤
      2*L n * Real.exp (Real.log n*(-1/2)) := by
  obtain ⟨hn0,_,_,_,_⟩ := L44_aux80 hn
  have hl := (L44_aux46 hn).1
  have ht : 1 ≤ ((A-i : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.sub_pos_of_lt hc)
  have he : Real.log 2 * L n = Real.log n := by
    unfold L
    rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hi' : Real.exp (Real.log n*(3/2)) ≤ (2 : ℝ)^i := by
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
    linarith only [he,mul_le_mul_of_nonneg_left hi
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le]
  have hd := mul_le_mul (one_le_pow₀ ht (n := 2)) hi' (Real.exp_pos _).le (by positivity)
  rw [one_mul] at hd
  have hv : (i : ℝ)+1 ≤ A := by exact_mod_cast hc
  have hh := mul_le_mul (Nat.cast_le.mpr hm) (hv.trans ha) (by positivity) hn0.le
  refine (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _ ) hd).trans ?_
  refine (div_le_div_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  rw [div_le_iff₀ (Real.exp_pos _), mul_assoc (2*L n), ← Real.exp_add,
    show Real.log n*(-1/2)+Real.log n*(3/2) = Real.log n by ring,Real.exp_log hn0]
  exact le_of_eq (mul_comm _ _)
theorem L44_aux87 (hn : cutoff ≤ n) :
    2*L n * Real.exp (Real.log n*(-1/2)) ≤ 1 := by
  obtain ⟨hL,hℓ⟩ := L44_aux46 hn
  obtain ⟨_,_,hl,_,he⟩ := L44_aux80 hn
  rw [show Real.log n*(-1/2) = -(Real.log n/2) by ring,Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),one_mul]
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) hL.ne']
  linarith only [Real.log_two_lt_d9,hℓ,hl,he]
set_option maxHeartbeats 900000 in
theorem L44_aux88 (hn : cutoff ≤ n) (h : Sparse n A x) (M K c : ℕ)
    (hM : 0 < (M : ℝ)) (hm : M ≤ n) (hk : K ≤ n) (hc : c ≤ M) (hc' : 0 < c)
    (ha : (c : ℝ) ≤ 2*L n) (hV : nu n A*n/(L n)^3 ≤ nu M c) :
    let U := fun i : ℕ => 2*(K : ℝ)^2*c.choose i*c.descFactorial i *
      Real.exp (Real.log 2*d i) / (M : ℝ)^i
    ∀ i < c, 3*L n ≤ 2*(i : ℝ) → U i ≤ powN n (-3/1000) := by
  intro U
  let t := 2*L n * Real.exp (Real.log n*(-1/2))
  let H := 2*(L n)^3 * Real.exp (Real.log n*(1-x))
  have hL := (L44_aux68 hn).1
  have hl := (L44_aux46 hn).1
  have ht : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1 := L44_aux87 hn
  have HH : 0 ≤ H := by unfold H; positivity
  have top : U c ≤ H := L44_aux85 hn h M K c hM hk hc hc' hV
  have step (i : ℕ) (hi : i < c) (hlg : 3*L n ≤ 2*(i : ℝ)) :
      U i ≤ U (i+1)*t := by
    have h0 : 0 ≤ U (i+1) := by unfold U; positivity
    exact (L44_aux56 M K c i hM hi).le.trans
      (mul_le_mul_of_nonneg_left (L44_aux86 hn M i hi hm ha hlg) h0)
  have bound (l i : ℕ) (e : c = i+l) (hi : 3*L n ≤ 2*(i : ℝ)) : U i ≤ H := by
    induction l generalizing i with
    | zero =>
      have : i = c := by omega
      rw [this]
      exact top
    | succ l ih =>
      have h' := ih (i+1) (by omega) (by rw [Nat.cast_add,Nat.cast_one]; linarith)
      exact (step i (by omega) hi).trans
        ((mul_le_mul h' ht1 ht HH).trans (le_of_eq (mul_one _)))
  intro i hi hlg
  have h' := bound (c-(i+1)) (i+1) (by omega)
    (by rw [Nat.cast_add,Nat.cast_one]; linarith)
  refine (step i hi hlg).trans ((mul_le_mul_of_nonneg_right h' ht).trans ?_)
  have hpow := L44_aux84 hn 5 (1-x+(-1/2)) (-3/1000) (by norm_num)
    (by linarith only [h.2.2.1])
  refine le_trans ?_ hpow
  rw [mul_add (Real.log n), Real.exp_add]
  unfold H t
  have hh : 4*(L n)^4 ≤ (L n)^5 := by
    linarith only [mul_le_mul_of_nonneg_right (show 4 ≤ L n by linarith) (pow_nonneg hl.le 4)]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right hh (by positivity))
theorem L44_aux89 (hn : cutoff ≤ n) (c : ℕ) (hc : (c : ℝ) ≤ 2*L n)
    (p q : ℝ) (hp : p+1/10000 ≤ q) :
    3*powN n p ≤ powN n q / ((c : ℝ)+1) := by
  have hl := (L44_aux68 hn).1
  have hn0 := (L44_aux80 hn).1
  have hu : 3*((c : ℝ)+1) ≤ (L n)^2 := by
    linarith only [hc,hl,mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ L n)]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < c+1)).mpr
  refine le_trans ?_ (L44_aux84 hn 2 p q (by norm_num) hp)
  rw [powN, Real.rpow_def_of_pos hn0]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
set_option maxHeartbeats 1200000 in
theorem L44_aux90 (hn : cutoff ≤ n) (h : Sparse n A x)
    (M K c : ℕ) (W : ℕ → ℝ)
    (hm : (n : ℝ) ≤ 2*M) (hm' : M ≤ n) (hk : K ≤ n) (hK : 0 < K)
    (hc : (c : ℝ) ≤ 2*L n) (hc' : 3 ≤ c) (hl : g n ≤ c) (hcm : c ≤ M)
    (he : (c : ℝ)*(Real.log n - Real.log M) ≤ 1)
    (hV : nu n A*n/(L n)^3 ≤ nu M c)
    (hw : ∀ i ≤ c, W i ≤ 2*(K : ℝ)^2*c.choose i*c.descFactorial i *
      Real.exp (Real.log 2*d i) / (M : ℝ)^i)
    (hz : ∀ i < 2, W i = 0) :
    let T := fun i : ℕ => -(i : ℝ)+Real.log 2/2*i*(i-g n) +
      32*Real.log (L n)*(c-(i : ℝ)+1)
    (∀ i ≤ c, i ≠ 2 → i ≠ c → W i ≤ powN n (-2/1000)/3/((c : ℝ)+1)) ∧
    (∑ i ∈ Finset.range (c+1),
      if 3*L n ≤ 2*(i : ℝ) then 0 else W i * Real.exp (1000001*i)) ≤ powN n (1/100) ∧
    (∑ i ∈ Finset.range (c+1),
      if 3*L n ≤ 2*(i : ℝ) then W i * Real.exp (-T i) else 0) ≤ K := by
  intro T
  have hn0 := (L44_aux80 hn).1
  have hM : 0 < (M : ℝ) := by linarith
  have hL := (L44_aux46 hn).1
  have hl0 := (L44_aux68 hn).1
  have hc0 : 0 < c := by omega
  have hpn (p : ℝ) : 0 < powN n p := by unfold powN; positivity
  have hmid := L44_aux89 hn c hc (-3/1000) (-2/1000) (by norm_num)
  have hs := L44_aux89 hn c hc (1/1000) (1/100) (by norm_num)
  have hm0 := L44_aux88 hn h M K c hM hm' hk hcm hc0 hc hV
  refine ⟨?_,L44_aux72 c _ _ ?_,L44_aux72 c _ _ ?_⟩
  · intro i hi hi' ne
    have hi'' : i < c := lt_of_le_of_ne hi ne
    have hp : W i ≤ powN n (-3/1000) := by
      by_cases h2 : i < 2
      · rw [hz i h2]; exact (hpn _).le
      by_cases hb : 3*L n ≤ 2*(i : ℝ)
      · exact (hw i hi).trans (hm0 i hi'' hb)
      have hv := (L44_aux83 hn M K c i hm hk hK hc hc0 (by omega)
        (le_of_not_ge hb)).2 (by omega)
      refine (hw i hi).trans (hv.trans ?_)
      unfold powN
      apply Real.rpow_le_rpow_of_exponent_le _ (by norm_num)
      exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hn0)
    linarith only [hmid,hp,show powN n (-2/1000)/3/((c : ℝ)+1) =
      (powN n (-2/1000)/((c : ℝ)+1))/3 by ring]
  · intro i hi
    have hu : 0 < powN n (1/100)/((c : ℝ)+1) := div_pos (hpn _) (by positivity)
    split
    · exact hu.le
    next hb =>
      by_cases h2 : i < 2
      · rw [hz i h2,zero_mul]; exact hu.le
      have hv := (L44_aux83 hn M K c i hm hk hK hc hc0 (by omega) (le_of_not_ge hb)).1
      have hh := (mul_le_mul_of_nonneg_right (hw i hi) (Real.exp_pos (1000001*i)).le).trans hv
      linarith only [hh,hs,hpn (1/1000)]
  · intro i hi
    split
    next hb =>
      have hi' : 1 ≤ i := by
        by_contra! h'
        have : i = 0 := by omega
        rw [this,Nat.cast_zero] at hb
        linarith
      have h1 : (i : ℝ) ≤ c := Nat.cast_le.mpr hi
      have h2 := Real.log_le_log hM (Nat.cast_le.mpr hm')
      have h3 := (mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h2)).trans he
      exact (mul_le_mul_of_nonneg_right (hw i hi) (Real.exp_pos _).le).trans
        (L44_aux76 M K c i hK hk hM hn0 hc hl
          (by linarith only [(L44_aux46 hn).2]) hL hi' hi h3)
    · positivity
set_option maxHeartbeats 1000000 in
theorem L44_aux91 (hn : cutoff ≤ n) (h : Sparse n A x) (c : ℕ) (hc : (c : ℝ) ≤ 2*L n) :
    let η := powN n (-2/1000)
    let μ := nu n A
    let X := powN n (497/1000)
    (L n)^20 * μ/n ≤ η ∧ (L n)^20 * n/μ^2 ≤ η ∧
      (L n)^20 / μ ≤ η ∧ (L n)^20 * n/μ * Real.exp (3/1000000*c) ≤ X := by
  intro η μ X
  have hn0 := (L44_aux80 hn).1
  have h1 : μ = Real.exp (Real.log n*x) := by
    unfold μ
    rw [h.2.1,powN,Real.rpow_def_of_pos hn0]
  have b (s t : ℝ) (hs : s + 1/10000 ≤ t) (z : ℝ)
      (hz : z ≤ Real.log n*s) : (L n)^20 * Real.exp z ≤ powN n t :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz)
      (by positivity : 0 ≤ (L n)^20)).trans (L44_aux84 hn 20 s t (by norm_num) hs)
  refine ⟨?_,?_,?_,?_⟩
  · have eq : μ/(n : ℝ) = Real.exp (Real.log n * (x-1)) := by
      rw [h1,mul_sub,mul_one,Real.exp_sub,Real.exp_log hn0]
    rw [mul_div_assoc,eq]
    exact b (x-1) _ (by linarith only [h.2.2.2]) _ le_rfl
  · have eq : (n : ℝ)/μ^2 = Real.exp (Real.log n * (1-2*x)) := by
      rw [show Real.log n*(1-2*x) = Real.log n-(Real.log n*x+Real.log n*x) by ring,
        Real.exp_sub, Real.exp_add, Real.exp_log hn0, h1, sq]
    rw [mul_div_assoc,eq]
    exact b (1-2*x) _ (by linarith only [h.2.2.1]) _ le_rfl
  · rw [div_eq_mul_inv,h1,← Real.exp_neg,← mul_neg]
    exact b (-x) _ (by linarith only [h.2.2.1]) _ le_rfl
  · have eq : (n : ℝ)/μ = Real.exp (Real.log n * (1-x)) := by
      rw [mul_sub,mul_one,Real.exp_sub,Real.exp_log hn0,h1]
    rw [mul_div_assoc,eq,mul_assoc,← Real.exp_add]
    apply b (1-x+1/10000) _ (by linarith only [h.2.2.1])
    linarith only [hc,(L44_aux80 hn).2.2.1,(L44_aux46 hn).1]
theorem L44_aux92 (n M L μ f τ : ℝ)
    (hn : 0 < n) (hM : n ≤ 2*M) (hl : 0 ≤ L)
    (hμ : 1 ≤ μ) (h : n-M ≤ 4*L*μ)
    (hf : 0 ≤ f) (hf' : f ≤ n*L) (ht : 0 ≤ τ) (ht' : τ ≤ 8*L/n)
    (he : τ ≤ 1/2) :
    2*f^2 * (2*Real.exp τ-1) / M^2 ≤ 2*f^2/n^2 + 320*L^3*μ/n := by
  have hm : 0 < M := by linarith
  have exp : Real.exp τ ≤ 1+2*τ := by
    refine (Real.exp_bound_div_one_sub_of_interval ht (by linarith)).trans
      ((div_le_iff₀ (by linarith : 0 < 1-τ)).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right he ht]
  have ratio : 1-M^2/n^2 ≤ 8*L*μ/n := by
    have ht := mul_le_mul_of_nonneg_left h hn.le
    field_simp
    linarith only [ht,sq_nonneg (M-n)]
  have base : 2*f^2/M^2 ≤ 8*L^2 := by
    have h1 : f ≤ 2*M*L := hf'.trans (mul_le_mul_of_nonneg_right hM hl)
    apply (div_le_iff₀ (by positivity : 0 < M^2)).mpr
    linarith only [mul_le_mul h1 h1 hf (by positivity)]
  have lost : 2*Real.exp τ-1 - M^2/n^2 ≤ 40*L*μ/n := by
    have h1 : 8*L/n ≤ 8*L*μ/n :=
      div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hμ hl]) hn.le
    linarith only [ratio,exp,h1,ht', show 40*L*μ/n = 5*(8*L*μ/n) by ring]
  have h0 : 0 ≤ μ := by linarith
  have hx := (mul_le_mul_of_nonneg_left lost (show 0 ≤ 2*f^2/M^2 by positivity)).trans
    (mul_le_mul_of_nonneg_right base (by positivity))
  have eq : 2*f^2/M^2*(M^2/n^2) = 2*f^2/n^2 := by field_simp
  rw [mul_sub,eq,div_mul_eq_mul_div,show 8*L^2*(40*L*μ/n) = 320*L^3*μ/n by ring] at hx
  linarith only [hx]
theorem L44_aux93 (L : ℝ) (hl : 1000 ≤ L) (i : ℕ) (hi : i ≤ 20) :
    L^i ≤ L^20 := pow_le_pow_right₀ (by linarith) hi
theorem L44_aux94 (L : ℝ) (hl : 1000 ≤ L) (i : ℕ) (hi : i < 20) :
    1000*L^i ≤ L^20 := by
  have hp : 0 ≤ L := by linarith
  refine le_trans ?_ (L44_aux93 L hl (i+1) hi)
  rw [pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left hl (pow_nonneg hp _)
set_option maxHeartbeats 900000 in
theorem L44_aux95 (n L μ f b N V U p : ℝ)
    (hn : 0 < n) (hl : 1000 ≤ L)
    (hμ : 1 ≤ μ) (hm : μ ≤ n) (hf : 0 ≤ f) (hf' : f ≤ n*L)
    (hb : 0 ≤ b) (hb' : b ≤ n) (hN : n^2/4 ≤ N) (hN' : N ≤ n^2/2)
    (hV : μ*n/L^3 ≤ V) (hU : μ*n/L^3 ≤ U) (hp : n^2/L^3 ≤ p) :
    2*f^2/n^2 ≤ f^2/N ∧ f^2/N ≤ 4*L^2 ∧
    b^2/V ≤ L^3*n/μ ∧ 0 ≤ 2*f/N ∧ 2*f/N ≤ 8*L/n ∧
    0 ≤ 2*(b/U)+2*n/p ∧ 2*(b/U)+2*n/p ≤ 4*L^3/μ := by
  have hL : 0 < L := by linarith
  have hμ0 : 0 < μ := by linarith
  have hn0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hu0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have h1 := (div_le_div_of_nonneg_left (sq_nonneg f) hn0 hN')
  have h2 := mul_le_mul hf' hf' hf (by positivity)
  have h3 := mul_le_mul hb' hb' hb hn.le
  refine ⟨?_,?_,?_,by positivity,?_,by positivity,?_⟩
  · exact le_trans (le_of_eq (by ring)) h1
  · apply (div_le_iff₀ hn0).mpr
    linarith only [h2,mul_le_mul_of_nonneg_left hN (sq_nonneg L)]
  · refine (div_le_div_of_nonneg_left (sq_nonneg b) (by positivity) hV).trans ?_
    apply (div_le_iff₀ (by positivity : 0 < μ*n/L^3)).mpr
    have he : L^3*n/μ*(μ*n/L^3) = n*n := by field_simp
    linarith only [h3,he]
  · rw [div_le_div_iff₀ hn0 hn]
    linarith only [mul_le_mul_of_nonneg_left hN hL.le,
      mul_le_mul_of_nonneg_right hf' hn.le]
  · have hc : b/U ≤ L^3/μ := by
      refine (div_le_div_of_nonneg_left hb (by positivity) hU).trans ?_
      rw [div_le_iff₀ (by positivity : 0 < μ*n/L^3)]
      exact hb'.trans (le_of_eq (by field_simp))
    have hd : n/p ≤ L^3/μ := by
      refine (div_le_div_of_nonneg_left hn.le (by positivity) hp).trans ?_
      refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ L^3) hμ0 hm)
      exact le_of_eq (by field_simp)
    simp only [div_eq_mul_inv] at hc hd ⊢
    linarith only [hc,hd]
theorem L44_aux96 (L μ n τ σ : ℝ) (hl : 1000 ≤ L) (_hn : 0 < n)
    (hm : 1 ≤ μ) (hm' : μ ≤ n)
    (ht : 0 ≤ τ) (ht' : τ ≤ 8*L/n) (hs : 0 ≤ σ) (hs' : σ ≤ 4*L^3/μ)
    (i c : ℕ) (hi : (i : ℝ) ≤ 2*L) :
    0 ≤ τ*d i+σ*(if 3*c < 4*i then 1 else 0) ∧
    τ*d i+σ*(if 3*c < 4*i then 1 else 0) ≤ 20*L^3/μ := by
  have hL : 0 < L := by linarith
  have hμ : 0 < μ := by linarith
  have hd : d i ≤ 2*L^2 := by
    by_cases h : i = 0
    · rw [h,show d 0 = 0 by norm_num [d]]
      positivity
    have h1 := Nat.pos_of_ne_zero h
    linarith only [L44_aux58 i h1, Nat.cast_nonneg (α := ℝ) i,
      mul_le_mul hi hi (Nat.cast_nonneg _) (by positivity)]
  have hu := (mul_le_mul_of_nonneg_left hd ht).trans
    (mul_le_mul_of_nonneg_right ht' (by positivity))
  have hv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 16*L^3) hμ hm'
  constructor
  · unfold d
    split <;> positivity
  · simp only [div_eq_mul_inv] at hs' hu hv ⊢
    split <;> linarith only [hs,hs',hu,hv]
set_option maxHeartbeats 1200000 in
theorem L44_aux97 (n M μ L N f τ lam z η : ℝ)
    (hn : 0 < n) (hm : n ≤ 2*M) (hl : 1000 ≤ L)
    (hμ : 1 ≤ μ) (hμ' : μ ≤ n) (h : n-M ≤ 4*L*μ)
    (hf : 0 ≤ f) (hf' : f ≤ n*L)
    (ht : 0 ≤ τ) (ht' : τ ≤ 8*L/n)
    (h1 : 2*f^2/n^2 ≤ f^2/N) (h2 : f^2/N ≤ 4*L^2)
    (hlam : 0 ≤ lam) (hlam' : lam ≤ L^3*n/μ)
    (hz : 0 ≤ z) (hz' : z ≤ 20*L^3/μ)
    (he : η ≤ 1/4) (h3 : L^20 * μ/n ≤ η)
    (h4 : L^20 * n/μ^2 ≤ η) (h5 : L^20/μ ≤ η) :
    20*L^3/μ ≤ 1/2 ∧
      2*f^2 * (2*Real.exp τ-1) / M^2 ≤ f^2/N + η/3 ∧
      lam*Real.exp z ≤ lam+η/3 ∧
      f^2/N+lam+η ≤ L^20*n/μ := by
  have hL : 0 < L := by linarith
  have hμ0 : 0 < μ := by linarith
  have h0 := L44_aux94 L hl 3 (by decide)
  have hp := L44_aux94 L hl 6 (by decide)
  have h6 : 20*L^3/μ ≤ 1/2 := by
    have e : 20*L^3 ≤ L^20 := by linarith only [h0,pow_pos hL 3]
    exact (div_le_div_of_nonneg_right e hμ0.le).trans (h5.trans (by linarith))
  have ht0 : τ ≤ 1/2 := by
    have t := L44_aux94 L hl 1 (by decide)
    exact ht'.trans ((div_le_div_of_nonneg_left (by positivity) hμ0 hμ').trans
      ((div_le_div_of_nonneg_right (by linarith only [hL,t]) hμ0.le).trans
      (h5.trans (by linarith))))
  refine ⟨h6,?_,?_,?_⟩
  · have hw := L44_aux92 n M L μ f τ hn hm hL.le hμ h hf hf' ht ht' ht0
    have ha : 1000*L^3*μ/n ≤ L^20*μ/n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h0 hμ0.le) hn.le
    rw [show 1000*L^3*μ/n = (25/8)*(320*L^3*μ/n) by ring] at ha
    linarith only [hw,h1,ha,h3,show 0 ≤ 320*L^3*μ/n by positivity]
  · have he0 := hz'.trans h6
    have hx : Real.exp z ≤ 1+2*z := by
      refine (Real.exp_bound_div_one_sub_of_interval hz (by linarith)).trans
        ((div_le_iff₀ (by linarith : 0 < 1-z)).mpr ?_)
      linarith only [mul_le_mul_of_nonneg_right he0 hz]
    have ha := mul_le_mul hlam' hz' hz (by positivity)
    have hb : 1000*L^6*n/μ^2 ≤ L^20*n/μ^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp hn.le) (sq_nonneg _)
    rw [show 1000*L^6*n/μ^2 = 50*((L^3*n/μ)*(20*L^3/μ)) by ring] at hb
    linarith only [ha,hb,h4,mul_le_mul_of_nonneg_left hx hlam,mul_nonneg hlam hz]
  · have h7 := L44_aux94 L hl 2 (by decide)
    have h8 := L44_aux94 L hl 0 (by decide)
    have h9 : 1 ≤ n/μ := (le_div_iff₀ hμ0).mpr (by linarith)
    have h10 := mul_le_mul_of_nonneg_left h9 (pow_nonneg hL.le 20)
    have h11 := mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ n/μ)
    rw [← mul_div_assoc,mul_one] at h10
    rw [← mul_div_assoc, ← mul_div_assoc,show 1000*L^3*n/μ = 1000*(L^3*n/μ) by ring] at h11
    linarith only [h7,h8,h10,h11,hlam',h2,he,show 0 ≤ L^20*n/μ by positivity]
theorem L44_aux98 {M K c : ℕ} (hr : Rounded n M K c r) (_hl : 0 < L n)
    (hc : (c : ℝ) ≤ 2*L n) (hc' : 1 ≤ c) :
    0 ≤ edgesIn c r ∧ edgesIn c r ≤ (M : ℝ)*L n ∧ r c ≤ K := by
  refine ⟨Finset.sum_nonneg (fun i _ => by unfold d; positivity),?_,?_⟩
  · have h : (M : ℝ) = ∑ i ∈ Finset.Icc 1 c, (i : ℝ)*(r i : ℝ) := by
      rw [← hr.2.1,Nat.cast_sum]
      simp only [Nat.cast_mul]
    rw [h,Finset.sum_mul]
    unfold edgesIn
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
    have h3 := (Nat.cast_le (α := ℝ)).mpr h2
    have h4 : d i ≤ (i : ℝ)*L n := by
      linarith only [L44_aux58 i h1,mul_le_mul_of_nonneg_left (h3.trans hc)
        (Nat.cast_nonneg (α := ℝ) i),Nat.cast_nonneg (α := ℝ) i]
    linarith only [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (r i))]
  · rw [← hr.1]
    exact Finset.single_le_sum (f := r) (fun i _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hc',le_rfl⟩)
theorem L44_aux99 (hn : cutoff ≤ n) (h : Sparse n A x) (u : ThinSetup n A k H j r) :
    let c := A-1
    let M := n-A*j
    let K := k-j
    3 ≤ c ∧ g n ≤ c ∧ (c : ℝ) ≤ 2*L n ∧
    (n : ℝ) ≤ 2*M ∧ M ≤ n ∧ c ≤ M ∧ K ≤ n ∧
    (n : ℝ)-M ≤ 4*L n*nu n A ∧ (c : ℝ)*(Real.log n - Real.log M) ≤ 1 ∧
    (n : ℝ)^2/4 ≤ d n ∧ d n ≤ (n : ℝ)^2/2 ∧ nu n A ≤ n := by
  intro c M K
  obtain ⟨hn0,hA,_,hAL,ha,hlow,_⟩ := L44_aux66 hn h
  obtain ⟨par,hm,_,_,_⟩ := L44_aux71 hn h u
  have hN := (L44_aux65 hn).2.2
  have hl := (L44_aux68 hn).1
  have hL := (L44_aux46 hn).1
  have hl' := mul_le_mul_of_nonneg_right hl hL.le
  have h2 : (n : ℝ) ≤ 2*M := by
    have h3 : 85*(n : ℝ) ≤ 100*M := by exact_mod_cast par.1
    linarith only [h3,hn0]
  have hm' : M ≤ n := par.2.1
  have hk : k+1 ≤ n := u.hk.2.1
  have hj : j ≤ H.card := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp u.hj).1
    omega
  have hj' : (j : ℝ) ≤ 2*nu n A := (Nat.cast_le.mpr hj).trans u.ht.1.1
  have hC : (c : ℝ)+1 = A := by unfold c; rw [Nat.cast_sub hA,Nat.cast_one]; ring
  have hc : (c : ℝ) ≤ 2*L n := by linarith only [ha,hC]
  have hcm : c ≤ M := (Nat.cast_le (α := ℝ)).mp (by linarith only [hl,hl',hc,hN,h2])
  have hcn : 3 ≤ c := by
    have : (3 : ℝ) ≤ c := by linarith only [hAL,hl,hC]
    exact_mod_cast this
  have hg : g n ≤ c := by change 188/100 ≤ (c : ℝ)-g n at hlow; linarith only [hlow]
  have htn : 2 ≤ (n : ℝ) := by linarith only [hl,hl',hN]
  have hdn := L44_aux58 n (Nat.cast_pos.mp hn0)
  refine ⟨hcn,hg,hc,h2,hm',hcm,by unfold K; omega,?_,?_,?_,?_,?_⟩
  · have ht : n ≤ M+A*j := by unfold M; omega
    have he := (Nat.cast_le (α := ℝ)).mpr ht
    rw [Nat.cast_add,Nat.cast_mul] at he
    linarith only [he,mul_le_mul ha hj' (Nat.cast_nonneg (α := ℝ) j) (by positivity)]
  · have h1 : (c : ℝ) ≤ A := by linarith only [hC]
    have h3 := Real.log_le_log hm (Nat.cast_le.mpr hm')
    exact (mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h3)).trans
      (L44_aux79 hn h u).2.2.2.2.2
  · linarith only [hdn,mul_le_mul_of_nonneg_left htn hn0.le]
  · linarith only [hdn,hn0]
  · obtain ⟨hμ,h'⟩ := L44_aux67 hn h
    have h1 : 1 ≤ (L n)^4 := one_le_pow₀ (by linarith)
    linarith only [h',mul_le_mul_of_nonneg_right h1
      (show 0 ≤ nu n A by linarith),hμ]
set_option maxHeartbeats 4000000 in
theorem L44_aux100 (hn : cutoff ≤ n) (h : Sparse n A x) (u : ThinSetup n A k H j r)
    (hη : powN n (-2/1000) ≤ 1/4) :
      let c := A-1
      let M := n-A*j
      let f := edgesIn c r
      let q := (r c : ℝ) / nu (leftV H).card c
      let τ := 2*f/d n
      let σ := 2*q + 2*n/pwr c
      let D := f^2/d n + (r c : ℝ)^2/nu M c
      let K := k-j
      let v := fun i : ℕ => (↑(∑ l ∈ Finset.Icc 1 c, r l * l.descFactorial i) : ℝ) *
        (Real.exp ((Real.log 2 + τ) * d i + σ * (if 3*c < 4*i then 1 else 0)) - 1)
      let W := fun i : ℕ => (∑ l ∈ Finset.Icc 1 c, (r l : ℝ)*(l.choose i : ℝ)) *
        (v i / (M : ℝ)^i)
      let T := fun i : ℕ => -(i : ℝ)+Real.log 2/2*i*(i-g n) +
        32*Real.log (L n)*(c-(i : ℝ)+1)
      let η := powN n (-2/1000)
      0 < (M : ℝ) ∧
        (∑ i ∈ Finset.range (c+1), W i) ≤ D + η ∧
        (∑ i ∈ Finset.range (c+1), W i * Real.exp (3/1000000 * i)) ≤ powN n (497/1000) ∧
        (∑ i ∈ Finset.range (c+1),
          if 3*L n ≤ 2*(i : ℝ) then 0 else W i * Real.exp (1000001*i)) ≤ powN n (1/100) ∧
        (∑ i ∈ Finset.range (c+1),
          if 3*L n ≤ 2*(i : ℝ) then W i * Real.exp (-T i) else 0) ≤ K := by
  intro c M f q τ σ D K v W T η
  obtain ⟨hc,hg,ha,hm,hm',hcm,hk,hsub,hlog,hN,hN',hμ'⟩ := L44_aux99 hn h u
  obtain ⟨hpar,hM,_,_,_⟩ := L44_aux71 hn h u
  have hK : 0 < K := hpar.2.2.1
  have hr : Rounded n M K c r := u.profile.1
  have hL := (L44_aux46 hn).1
  have hl := (L44_aux68 hn).1
  have hn0 := (L44_aux80 hn).1
  have hc0 : 0 < c := by omega
  have hc1 : 1 ≤ c := hc0
  have hμ := (L44_aux67 hn h).1
  have hf' := L44_aux98 hr hL ha hc1
  have hf : f ≤ n*L n := hf'.2.1.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hm') hL.le)
  have hb : (r c : ℝ) ≤ n := Nat.cast_le.mpr (hf'.2.2.trans hk)
  have hr' := L44_aux79 hn h u
  let V := nu M c
  let lam := (r c : ℝ)^2/V
  have hv0 : 0 < V := hr'.1
  have hlam : 0 ≤ lam := by unfold lam; positivity
  have hV : nu n A*n/(L n)^3 ≤ V := hr'.2.2.1
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := L44_aux95 n (L n) (nu n A) f (r c)
    (d n) V (nu (leftV H).card c) (pwr c) hn0 hl hμ hμ' hf'.1 hf
    (Nat.cast_nonneg _) hb hN hN' hV hr'.2.2.2.1 hr'.2.2.2.2.1
  obtain ⟨he1,he2,he3,he4⟩ := L44_aux91 hn h c ha
  have hτ : 0 ≤ τ := h4
  have hσ : 0 ≤ σ := h6
  have h8 (i : ℕ) (hi : i ≤ c) := L44_aux96 (L n) (nu n A) n τ σ
    hl hn0 hμ hμ' h4 h5 h6 h7 i c ((Nat.cast_le.mpr hi).trans ha)
  have hc' : 3*c < 4*c := by omega
  have h9 := h8 c le_rfl
  rw [if_pos hc',mul_one] at h9
  obtain ⟨hsmall,hpair,htop,hD⟩ := L44_aux97 n M (nu n A) (L n) (d n) f τ lam
    (τ*d c + σ) η hn0 hm hl hμ hμ' hsub hf'.1 hf h4 h5 h1 h2 hlam h3 h9.1 h9.2
    hη he1 he2 he3
  have hbound (i : ℕ) (hi : i ≤ c) :
      W i ≤ 2*(K : ℝ)^2*c.choose i*c.descFactorial i * Real.exp (Real.log 2*d i) / (M : ℝ)^i :=
    L44_aux54 M K c i r τ σ hr.1
      (((h8 i hi).2.trans hsmall).trans (by linarith only [Real.log_two_gt_d9]))
  have hz (i : ℕ) (hi : i < 2) : W i = 0 := by
    have hd : d i = 0 := by unfold d; rw [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero]
    simp [W,v,hd,show ¬3*c < 4*i by omega]
  have hw (i : ℕ) : 0 ≤ W i := by
    have hln : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    unfold W v
    apply mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (Nat.cast_nonneg _)
    apply sub_nonneg.mpr
    rw [← Real.exp_zero, Real.exp_le_exp]
    unfold d
    split <;> positivity
  obtain ⟨mid,small,big⟩ := L44_aux90 hn h M K c W hm hm' hk hK ha hc hg hcm hlog hV
    hbound hz
  have hη' : 0 ≤ η := by unfold η powN; positivity
  have hpair' : W 2 ≤ f^2/d n + η/3 :=
    (L44_aux50 c M r τ σ hc).le.trans hpair
  have htop' : W c ≤ lam+η/3 := (L44_aux52 c M r τ σ hcm hc0).trans htop
  have hb' : (∑ i ∈ Finset.range (c+1), W i) ≤ D + η :=
    L44_aux73 c hc W (f^2/d n) lam η hη' hpair' htop' mid
  refine ⟨hM,hb',L44_aux74 c W D η _ hb' hw ?_,small,big⟩
  exact (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le).trans he4
set_option maxHeartbeats 700000 in
theorem L44_aux101 (hn : cutoff ≤ n) :
    let s := Real.sqrt (L n)
    let E := Real.exp (-1000000)
    1000000000 ≤ s ∧ 1000000000*(1+Real.log (L n)) ≤ s ∧
      10000000000 ≤ E*s ∧ 1000000000 ≤ L n := by
  intro s E
  obtain ⟨hl,hℓ⟩ := L44_aux46 hn
  have hs : 0 < s := Real.sqrt_pos_of_pos hl
  have he : Real.log s = Real.log (L n)/2 := Real.log_sqrt hl.le
  have ht := L44_aux64 (show 0 ≤ Real.log s by linarith only [hℓ,he])
  rw [Real.exp_log hs,he] at ht
  have h1 : 1000000000*(1+Real.log (L n)) ≤ s := by
    linarith only [ht,hℓ,mul_le_mul_of_nonneg_left hℓ
      (show 0 ≤ Real.log (L n) by linarith)]
  have h2 : 1000000000 ≤ s := by linarith only [h1,hℓ]
  refine ⟨h2,h1,?_,h2.trans (L44_aux68 hn).2.2⟩
  have h3 := Real.add_one_le_exp (-1000000+Real.log s)
  rw [Real.exp_add, Real.exp_log hs] at h3
  unfold E
  linarith only [h3,he,hℓ]
theorem L44_aux102 (hn : cutoff ≤ n) :
    40000*(L n)^5 * Real.exp (Real.log 2 * (10*Real.sqrt (L n))) ≤ n := by
  obtain ⟨hs,hℓ,_,hl⟩ := L44_aux101 hn
  obtain ⟨hL,hll⟩ := L44_aux46 hn
  obtain ⟨hn0,_,hlog,_,_⟩ := L44_aux80 hn
  have h0 := Real.sqrt_nonneg (L n)
  have ht := mul_le_mul_of_nonneg_right hs h0
  rw [← sq,Real.sq_sqrt hL.le] at ht
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 40000 ≤ L n by linarith) (pow_nonneg hL.le 5))
    (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ (le_of_eq (Real.exp_log hn0))
  rw [show L n*(L n)^5 = (L n)^6 by ring,
    ← Real.exp_log (pow_pos hL 6),Real.log_pow, ← Real.exp_add,Real.exp_le_exp]
  norm_num
  linarith only [hℓ,hll,hlog,ht,hs,mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le h0]
theorem L44_aux103 (hn : cutoff ≤ n) (K : ℕ) (hk : (n : ℝ) ≤ 4*L n*K) :
    K * Real.exp (3*(Real.log 2)^2/4) +
      (L n)^4 * Real.exp (Real.log 2 * (10 * Real.sqrt (L n))) ≤
      K * Real.exp (361/1000) := by
  have hL := (L44_aux46 hn).1
  have hcost : (L n)^4 * Real.exp (Real.log 2 * (10 * Real.sqrt (L n))) ≤
      (K : ℝ)/10000 := by
    apply (mul_le_mul_iff_right₀ hL).mp
    linarith only [(L44_aux102 hn).trans hk]
  let b := 3*(Real.log 2)^2/4
  have h0 : 0 ≤ b := by unfold b; positivity
  have hb : b + 1/10000 ≤ 361/1000 := by
    have ha := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have ha' := Real.log_two_lt_d9.le
    unfold b
    linarith only [mul_le_mul ha' ha' ha.le (by norm_num)]
  have he : 1 ≤ Real.exp b := by rw [← Real.exp_zero,Real.exp_le_exp]; exact h0
  have h1 := Real.exp_le_exp.mpr hb
  rw [Real.exp_add] at h1
  have h2 : Real.exp b + 1/10000 ≤ Real.exp (361/1000) := by
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/10000)) (Real.exp_pos b).le
    linarith only [h3,h1,he]
  change K*Real.exp b + _ ≤ _
  linarith only [hcost,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) K)]
theorem L44_aux104 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) :
    let M := n-A*j
    let K := k-j
    let s := Real.sqrt (L n)
    L n*K ≤ M ∧
    1000001 ≤ 10*s ∧ 2000*(10*s) ≤ L n ∧ 32*Real.log (L n) ≤ 10*s ∧
    30*K*(10*s) ≤ Real.exp (-1000000)*M/2000 ∧
    (∀ l : ℕ, l ≤ A-1 → (l : ℝ)*((M : ℝ)/K - g n) ≤ 10*s) := by
  intro M K s
  obtain ⟨par,_,_,hr,_⟩ := L44_aux71 hn h u
  have hp : 0 < K := par.2.2.1
  have hp' : 0 < (K : ℝ) := Nat.cast_pos.mpr hp
  obtain ⟨hs,hℓ,he,hl⟩ := L44_aux101 hn
  have hL := (L44_aux46 hn).1
  have hll := (L44_aux46 hn).2
  have h0 : 0 < s := Real.sqrt_pos_of_pos hL
  have hs2 : s*s = L n := by rw [← sq]; exact Real.sq_sqrt hL.le
  have h1 : L n*K ≤ M := by
    apply (le_div_iff₀ hp').mp
    have hh : |(M : ℝ)/K-g n| ≤ 1 := par.2.2.2.1
    have hu := (L44_aux66 hn h).2.2.2.1
    linarith only [hu,(abs_le.mp h.1).2,(abs_le.mp hh).1,hl]
  refine ⟨h1,by linarith only [hs],?_,by linarith only [hℓ,hll],?_,?_⟩
  · linarith only [hs2,mul_le_mul_of_nonneg_right hs h0.le,h0]
  · have h2 := mul_le_mul_of_nonneg_right he h0.le
    rw [mul_assoc (Real.exp _) s s,hs2] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 hp'.le
    have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-1000000)).le
    linarith only [h3,h4,mul_pos h0 hp']
  · intro l hl'
    have ht : (l : ℝ) ≤ 2*L n :=
      (Nat.cast_le.mpr hl').trans (L44_aux99 hn h u).2.2.1
    have hh : (M : ℝ)/K - g n ≤ 2/s := (abs_le.mp hr).2
    have hb := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) l)
    refine hb.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ h0]
    linarith only [ht,hL,hs2]
theorem L44_aux105 (hn : cutoff ≤ n) :
    let η := powN n (-2/1000)
    0 < η ∧ η ≤ 1/4 ∧ 7*η ≤ eps n := by
  intro η
  obtain ⟨hn0,hlog,_,hlog',_⟩ := L44_aux80 hn
  have hL := (L44_aux46 hn).1
  have hl := (L44_aux101 hn).2.2.2
  have hp : 0 < η := by unfold η powN; positivity
  have h1 : (L n)^2 * η ≤ 1 := by
    have h := L44_aux84 hn 2 (-2/1000) 0 (by norm_num) (by norm_num)
    unfold η powN
    rw [Real.rpow_def_of_pos hn0]
    simpa only [powN,Real.rpow_zero] using h
  have h2 := mul_le_mul_of_nonneg_right hl hL.le
  have h3 : 1000000*η ≤ 1 := by
    have h4 : 1000000 ≤ (L n)^2 := by linarith only [hl,h2]
    linarith only [h1,mul_le_mul_of_nonneg_right h4 hp.le]
  refine ⟨hp,by linarith only [h3],?_⟩
  unfold eps err
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr
  apply le_min
  · linarith only [h3]
  · apply (le_div_iff₀ hlog).mpr
    have h4 : 700 * Real.log n ≤ (L n)^2 := by linarith only [hlog',h2,hL]
    linarith only [h1,mul_le_mul_of_nonneg_right h4 hp.le]
theorem L44_aux106 (hn : cutoff ≤ n) (M K : ℕ)
    (hm : (n : ℝ) ≤ 2*M) (hk : L n*K ≤ M) :
    let η := powN n (-2/1000)
    let R := powN n (498/1000)
    let X := powN n (497/1000)
    let Y := powN n (1/100)
    R^2/M ≤ η ∧ X + 1/η ≤ R/1000000 ∧
      X + Y + 1/η ≤ (M : ℝ)/1000000 ∧
      K + Y + 1/η ≤ Real.exp (-1000000)*M/2000 := by
  intro η R X Y
  have hn0 := (L44_aux80 hn).1
  have hn1 : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp hn0)
  have hM : 0 < (M : ℝ) := by linarith
  have hl := (L44_aux101 hn).2.2.2
  have hL := (L44_aux46 hn).1
  have ht := mul_le_mul_of_nonneg_right hl hL.le
  have he : 10000000000 ≤ Real.exp (-1000000)*L n :=
    (L44_aux101 hn).2.2.1.trans
      (mul_le_mul_of_nonneg_left (L44_aux68 hn).2.2 (Real.exp_pos _).le)
  have hη : 0 < η := (L44_aux105 hn).1
  have hx : 0 < X := by unfold X powN; positivity
  have hx' : 1/η ≤ X := by
    unfold η X powN
    rw [one_div, ← Real.rpow_neg hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hy : Y ≤ X := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hXR : (L n)^2 * X ≤ R := by
    unfold X powN
    rw [Real.rpow_def_of_pos hn0]
    exact L44_aux84 hn 2 _ _ (by norm_num) (by norm_num)
  have hXn : (L n)^2 * X ≤ n := by
    have h := L44_aux84 hn 2 (497/1000) 1 (by norm_num) (by norm_num)
    unfold X powN
    rw [Real.rpow_def_of_pos hn0]
    simpa only [powN,Real.rpow_one] using h
  have hL2 : 10000000 ≤ (L n)^2 := by linarith only [ht,hl]
  have hzx := mul_le_mul_of_nonneg_right hL2 hx.le
  refine ⟨?_,by linarith only [hzx,hXR,hx,hx'],by linarith only [hzx,hXn,hx,hx',hy,hm],?_⟩
  · apply (div_le_iff₀ hM).mpr
    have hsmall := L44_aux84 hn 2 (-4/1000) (-2/1000) (by norm_num) (by norm_num)
    have h1 : 2 * Real.exp (Real.log n * (-4/1000)) ≤ η :=
      (mul_le_mul_of_nonneg_right (by linarith only [hL2] : 2 ≤ (L n)^2)
        (Real.exp_pos _).le).trans hsmall
    have h2 : R^2 = Real.exp (Real.log n * (-4/1000)) * n := by
      unfold R powN
      rw [Real.rpow_def_of_pos hn0, sq, ← Real.exp_add,
          show Real.log n * (498/1000) + Real.log n * (498/1000) =
            Real.log n * (-4/1000) + Real.log n by ring, Real.exp_add, Real.exp_log hn0]
    linarith only [h2,mul_le_mul_of_nonneg_right h1 hn0.le,
      mul_le_mul_of_nonneg_left hm hη.le]
  · apply (mul_le_mul_iff_right₀ hL).mp
    have h1 : 2*L n ≤ (L n)^2 := by linarith only [ht,hL]
    have h2 := mul_le_mul_of_nonneg_right h1 hx.le
    linarith only [h2,hXn,hm,hk,mul_le_mul_of_nonneg_left hy hL.le,
      mul_le_mul_of_nonneg_left hx' hL.le,mul_le_mul_of_nonneg_right he hM.le,hM]
theorem L44 (hn : cutoff ≤ n) (h : Sparse n A x) (cat : Catalog n)
    (u : ThinSetup n A k H j r) : (sparseTrial A k H j r).FarSum := by
  obtain ⟨par,hM,hc,_,hk⟩ := L44_aux71 hn h u
  obtain ⟨hKM,hz,hz',hκ,he,hm⟩ := L44_aux104 hn h u
  obtain ⟨hη0,hη,heps⟩ := L44_aux105 hn
  obtain ⟨_,hb,ht,hs,hb'⟩ := L44_aux100 hn h u hη
  obtain ⟨hR,h1,h2,h3⟩ := L44_aux106 hn (n-A*j) (k-j) (L44_aux99 hn h u).2.2.2.1 hKM
  exact L44_aux44 cat u
    ⟨par,hM,10*Real.sqrt (L n),32*Real.log (L n),powN n (-2/1000),
      powN n (497/1000),powN n (1/100),hz,hz',hκ,he,hc,
      (L44_aux66 hn h).2.2.2.2.2.2,hm,le_rfl,L44_aux103 hn _ hk,hR,
      hη0,hη,heps,h1,h2,h3,hb,ht,hs,hb'⟩
theorem L45_aux1 {α : Type} (E : Finset α) (w : α → ℝ) :
    (∑ T ∈ E.powerset, Real.exp (∑ e ∈ T, w e)) ≤
      Real.exp (∑ e ∈ E, Real.exp (w e)) := by
  simp only [Real.exp_sum]
  rw [← Finset.prod_add_one]
  exact Finset.prod_le_prod (fun _ _ => by positivity)
    (fun i _ => Real.add_one_le_exp _)
theorem L45_aux2 {α : Type} (E : Finset α) (v : ℝ) :
    (∑ T ∈ E.powerset, Real.exp (T.card * v)) ≤
      Real.exp (E.card * Real.exp v) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using L45_aux1 E (fun _ => v)
theorem L45_aux3 {α β : Type} [DecidableEq β] (E : Finset α) (f : α → ℝ)
    (T : Finset β) (k : α → β) (w : β → ℝ) (b c : ℝ)
    (hk : ∀ e ∈ E, k e ∈ T)
    (hw : (∑ y ∈ T, Real.exp (w y)) ≤ Real.exp b)
    (hr : ∀ y ∈ T, (∑ e ∈ E with k e = y, Real.exp (f e - w y)) ≤ Real.exp c) :
    (∑ e ∈ E, Real.exp (f e)) ≤ Real.exp (b+c) := by
  rw [← Finset.sum_fiberwise_of_maps_to hk, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr y hy) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [← Real.exp_add, show w y + (f e - w y) = f e by ring]
theorem L45_aux4 {α β : Type} (E : Finset α) (f : α → ℝ)
    (T : Finset β) (k : α → β) (w : β → ℝ) (b : ℝ)
    (hk : ∀ e ∈ E, k e ∈ T)
    (hi : ∀ e ∈ E, ∀ e' ∈ E, k e = k e' → e = e')
    (hf : ∀ e ∈ E, f e ≤ w (k e))
    (hw : (∑ y ∈ T, Real.exp (w y)) ≤ Real.exp b) :
    (∑ e ∈ E, Real.exp (f e)) ≤ Real.exp b := by
  have h : Set.InjOn k (E : Set α) := fun e he e' he' heq => hi e he e' he' heq
  have ht : E.image k ⊆ T := Finset.image_subset_iff.mpr hk
  refine le_trans ?_ ((Finset.sum_le_sum_of_subset_of_nonneg ht
    (fun i _ _ => (Real.exp_pos (w i)).le)).trans hw)
  rw [Finset.sum_image h]
  exact Finset.sum_le_sum fun e he => Real.exp_le_exp.mpr (hf e he)
theorem L45_aux5 {P : Fam n} (hp : disj P) (V : Block n)
    (hnc : ∀ U ∈ P, 2*((U ∩ V).card : ℝ) < 3*L n) :
    ∃ T : Block n, T ⊆ V ∧
      V \ T ⊆ unionV (P.filter fun U => (U ∩ T).Nonempty) ∧
      (↑(pairs V ∩ inside P).card : ℝ) ≤ (3*L n/4)*((V \ T).card : ℝ) := by
  let D := P.filter fun U => (U ∩ V).Nonempty
  by_cases hz : V.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp hz]
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    simp [pairs]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro Z h
    obtain ⟨ha,hb⟩ := Finset.mem_powersetCard.mp (Finset.mem_inter.mp h).1
    have := Finset.card_le_card ha
    simp [hb] at this
  let p : Block n → Fin n := fun U =>
    if h : (U ∩ V).Nonempty then h.choose else hz.choose
  have hd (U : Block n) (hu : U ∈ D) := (Finset.mem_filter.mp hu).1
  have hm (U : Block n) (hu : U ∈ D) : p U ∈ U ∩ V := by
    have ha := (Finset.mem_filter.mp hu).2
    simp only [p, dif_pos ha]
    exact ha.choose_spec
  let F := fun U : Block n => (U ∩ V).erase (p U)
  let E := D.biUnion F
  have hf (U : Block n) : F U ⊆ U :=
    fun _ h => (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).1
  have he : E ⊆ V := by
    exact Finset.biUnion_subset.mpr fun U _ _ h =>
      (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).2
  have hdj : (D : Set (Block n)).PairwiseDisjoint F :=
    fun U hu W hw hne => (hp (hd U hu) (hd W hw) hne).mono (hf _) (hf _)
  refine ⟨V \ E, Finset.sdiff_subset, ?_, ?_⟩
  · intro i hi
    obtain ⟨hiv, hi'⟩ := Finset.mem_sdiff.mp hi
    have hie : i ∈ E := by
      by_contra h
      exact hi' (Finset.mem_sdiff.mpr ⟨hiv,h⟩)
    obtain ⟨U, hu, hiu⟩ := Finset.mem_biUnion.mp hie
    refine Finset.mem_biUnion.mpr ⟨U, Finset.mem_filter.mpr ⟨hd U hu, ?_⟩, hf U hiu⟩
    obtain ⟨hpu,hpv⟩ := Finset.mem_inter.mp (hm U hu)
    refine ⟨p U, Finset.mem_inter.mpr ⟨hpu, Finset.mem_sdiff.mpr ⟨hpv, ?_⟩⟩⟩
    intro h
    obtain ⟨W,hw,hw'⟩ := Finset.mem_biUnion.mp h
    by_cases huw : U = W
    · subst W
      exact Finset.notMem_erase _ _ hw'
    exact Finset.disjoint_left.mp (hp (hd U hu) (hd W hw) huw) hpu (hf W hw')
  have heq : V \ (V \ E) = E := by
    ext i
    simp only [Finset.mem_sdiff]
    have := @he i
    tauto
  have hsub : pairs V ∩ inside P ⊆ D.biUnion (fun U => pairs (U ∩ V)) := by
    intro Z hz
    obtain ⟨hv,hp'⟩ := Finset.mem_inter.mp hz
    obtain ⟨U,hu,hzu⟩ := Finset.mem_biUnion.mp hp'
    obtain ⟨hzv,h2⟩ := Finset.mem_powersetCard.mp hv
    have hzuv : Z ⊆ U ∩ V := fun i h => Finset.mem_inter.mpr
      ⟨(Finset.mem_powersetCard.mp hzu).1 h, hzv h⟩
    have hpos : (U ∩ V).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_le_card hzuv
      omega)
    exact Finset.mem_biUnion.mpr ⟨U, Finset.mem_filter.mpr ⟨hu,hpos⟩,
      Finset.mem_powersetCard.mpr ⟨hzuv,h2⟩⟩
  rw [heq, show E.card = ∑ U ∈ D, (F U).card from Finset.card_biUnion hdj,
    Nat.cast_sum, Finset.mul_sum]
  refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans
    Finset.card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro U hu
  have hh := hnc U (hd U hu)
  have eq : ((F U).card : ℝ) + 1 = ((U ∩ V).card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one (hm U hu)
  unfold pairs
  rw [Finset.card_powersetCard, Nat.cast_choose_two]
  nlinarith only [eq, mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg (α := ℝ) (F U).card),
    congrArg (fun x : ℝ => x * ((U ∩ V).card : ℝ)) eq]
theorem L45_aux6 {P : Fam n} (hp : disj P)
    (hb : ∀ U ∈ P, (U.card : ℝ) ≤ 3 * L n) (hl : 0 ≤ L n) (T : Block n) :
    ((unionV (P.filter fun U => (U ∩ T).Nonempty)).card : ℝ) ≤
      T.card * (3*L n) := by
  let D := P.filter fun U => (U ∩ T).Nonempty
  have hj : (D : Set (Block n)).PairwiseDisjoint (fun U => U ∩ T) :=
    fun _ hu _ hw hne => (hp (Finset.mem_filter.mp hu).1
      (Finset.mem_filter.mp hw).1 hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have ht : D.biUnion (fun U => U ∩ T) ⊆ T :=
    Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right
  have hd : D.card ≤ T.card := by
    refine le_trans ?_ (Finset.card_le_card ht)
    rw [Finset.card_biUnion hj]
    calc
      _ = ∑ _U ∈ D, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun U hu => Finset.card_pos.mpr (Finset.mem_filter.mp hu).2
  by_cases he : D.Nonempty
  · obtain ⟨U,hu⟩ := he
    have hl := (Nat.cast_nonneg (α := ℝ) U.card).trans (hb U (Finset.mem_filter.mp hu).1)
    change ((D.biUnion id).card : ℝ) ≤ _
    refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _U ∈ D, 3 * L n := Finset.sum_le_sum fun W hw =>
          hb W (Finset.mem_filter.mp hw).1
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hl
  · change ((D.biUnion id).card : ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp only [Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero]
    positivity
set_option maxHeartbeats 800000 in
theorem L45_aux7 {P : Fam n} (hp : disj P)
    (hb : ∀ U ∈ P, (U.card : ℝ) ≤ 3 * L n) (W : Block n) (t : ℝ)
    (hl : 0 ≤ L n) (ht : 3*L n * Real.exp (3*L n/4 * Real.log 2 - t) ≤ 1)
    (hs : W.card * Real.exp (1-t) ≤ 4*L n)
    (B : Fam n)
    (hv : ∀ V ∈ B, V ⊆ W ∧ ∀ U ∈ P, 2*((U ∩ V).card : ℝ) < 3*L n) :
    (∑ V ∈ B, Real.exp (Real.log 2 * ((pairs V ∩ inside P).card : ℝ) -
      t * V.card - 4*L n)) ≤ 1 := by
  let F := fun V : Block n => Real.log 2 * ((pairs V ∩ inside P).card : ℝ) -
    t * V.card
  have hrep : ∀ V : Block n, ∃ T : Block n, V ∈ B → T ⊆ V ∧
      V \ T ⊆ unionV (P.filter fun U => (U ∩ T).Nonempty) ∧
      (↑(pairs V ∩ inside P).card : ℝ) ≤ (3*L n/4)*((V \ T).card : ℝ) := by
    intro V
    by_cases h : V ∈ B
    · obtain ⟨T,hT⟩ := L45_aux5 hp V (hv V h).2
      exact ⟨T,fun _ => hT⟩
    exact ⟨∅,fun hh => (h hh).elim⟩
  choose k hk using hrep
  let q := 3*L n/4 * Real.log 2 - t
  have hf : (∑ V ∈ B, Real.exp (F V)) ≤ Real.exp (4*L n) := by
    rw [← add_zero (4*L n)]
    apply L45_aux3 B F W.powerset k (fun T => T.card * (1-t)) _ 0
    · exact fun V hV => Finset.mem_powerset.mpr
        (fun _ h => (hv V hV).1 ((hk V hV).1 h))
    · exact (L45_aux2 W _).trans (Real.exp_le_exp.mpr hs)
    intro T _
    let E := unionV (P.filter fun U => (U ∩ T).Nonempty)
    apply L45_aux4 _ _ E.powerset (fun V => V \ T) (fun X => X.card*q - T.card)
    · intro V hV
      obtain ⟨hv',he⟩ := Finset.mem_filter.mp hV
      subst T
      exact Finset.mem_powerset.mpr (hk V hv').2.1
    · intro V hV U hU he
      obtain ⟨hv',heV⟩ := Finset.mem_filter.mp hV
      obtain ⟨hu',heU⟩ := Finset.mem_filter.mp hU
      have h1 : T ⊆ V := heV ▸ (hk V hv').1
      have h2 : T ⊆ U := heU ▸ (hk U hu').1
      rw [← Finset.sdiff_union_of_subset h1, he, Finset.sdiff_union_of_subset h2]
    · intro V hV
      obtain ⟨hv',he⟩ := Finset.mem_filter.mp hV
      subst T
      obtain ⟨hs',_,hi⟩ := hk V hv'
      have heq : ((V \ k V).card : ℝ) + (k V).card = V.card := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hs'
      have hlog : 0 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      dsimp only [F, q]
      linarith only [mul_le_mul_of_nonneg_left hi hlog, Nat.cast_nonneg (α := ℝ) (k V).card,
        congrArg (fun x : ℝ => t * x) heq]
    simp only [Real.exp_sub, ← Finset.sum_div,Real.exp_zero]
    apply (div_le_one (Real.exp_pos _)).mpr
    refine (L45_aux2 E q).trans (Real.exp_le_exp.mpr ?_)
    have he : (E.card : ℝ) ≤ T.card * (3*L n) := L45_aux6 hp hb hl T
    have hq : 3*L n * Real.exp q ≤ 1 := ht
    exact le_trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
      (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hq
        (Nat.cast_nonneg _)).trans (by simp))
  change (∑ V ∈ B, Real.exp (F V - 4*L n)) ≤ 1
  simp only [Real.exp_sub, ← Finset.sum_div]
  exact (div_le_one (Real.exp_pos _)).mpr hf
theorem L45_aux8 (hn : cutoff ≤ n) :
    0 < (n : ℝ) ∧ 10^16 ≤ L n ∧
    Real.log n = L n * Real.log 2 ∧ Real.exp (Real.log n) = n ∧
    10^8 ≤ Real.sqrt (L n) ∧ Real.log (L n) ≤ 2*Real.sqrt (L n) ∧
    2*L n - 7*Real.sqrt (L n) ≤ g n ∧ g n ≤ 2*L n := by
  have hcut (f : ℕ → ℕ) (hf : ∀ a, f a = 2^a) (h : f^[5] 10000 ≤ n) :
      ∃ m : ℕ, (10:ℕ)^16 ≤ m ∧ 2^m ≤ n := by
    have hstep (i : ℕ) : f^[i] 10000 ≤ f^[i+1] 10000 := by
      rw [Function.iterate_succ_apply',hf]
      exact Nat.lt_two_pow_self.le
    have hbase : (10:ℕ)^16 ≤ f^[4] 10000 := by
      refine le_trans (b := (2:ℕ)^60) (by norm_num) ?_
      refine le_trans ?_ ((hstep 1).trans ((hstep 2).trans (hstep 3)))
      change 2^60 ≤ f 10000
      rw [hf]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    refine ⟨f^[4] 10000,hbase,?_⟩
    rw [Function.iterate_succ_apply' f 4 10000,hf] at h
    exact h
  have hexx := hcut (fun a => 2^a) (fun _ => rfl) hn
  clear hn hcut
  obtain ⟨m,hm,hn'⟩ := hexx
  have hc : (2:ℝ)^m ≤ (n : ℝ) := by exact_mod_cast hn'
  have hm' : (10:ℝ)^16 ≤ (m:ℝ) := by exact_mod_cast hm
  have np : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hc
  have h2 : 0.69 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2p : 0 < Real.log 2 := by linarith
  have hl : 10^16 ≤ L n := by
    have h := Real.log_le_log (by positivity) hc
    rw [Real.log_pow] at h
    exact (le_div_iff₀ h2p).mpr ((mul_le_mul_of_nonneg_right hm' h2p.le).trans h)
  have hl1 : 1 ≤ L n := by linarith
  have h0 : 0 < L n := by linarith
  have hr := Real.sqrt_nonneg (L n)
  have he := Real.sq_sqrt h0.le
  have hr1 : 10^8 ≤ Real.sqrt (L n) := by nlinarith only [he,hl,hr]
  have hlr : Real.log (L n) ≤ 2 * Real.sqrt (L n) := by
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.sqrt (L n))
    rw [Real.log_sqrt h0.le] at hh
    linarith
  refine ⟨np,hl,(div_mul_cancel₀ _ h2p.ne').symm,Real.exp_log np,hr1,hlr,?_,?_⟩
  · have h : 2*Real.log (L n) / Real.log 2 ≤ 7*Real.sqrt (L n) - 2 := by
      apply (div_le_iff₀ h2p).mpr
      linarith only [hlr,hr1,mul_le_mul_of_nonneg_left h2
        (by linarith : 0 ≤ 7*Real.sqrt (L n)-2)]
    unfold g
    linarith
  · have hh : 0 ≤ 2*Real.log (L n) / Real.log 2 :=
      div_nonneg (by linarith [Real.log_nonneg hl1]) h2p.le
    unfold g
    linarith
theorem L45_aux9 (hn : cutoff ≤ n) {s : ℝ}
    (hs : s ≤ Real.exp (-1000000) * n) :
    ∃ D : ℝ, 1000000 ≤ D ∧ D ≤ 0.95*Real.log n ∧
      s ≤ Real.exp (Real.log n - D) ∧
      Real.exp (Real.log n - D) ≤ max s (Real.exp (Real.log n / 20)) := by
  obtain ⟨np,hl,he,hexp,_⟩ := L45_aux8 hn
  have hN : 10^15 ≤ Real.log n := by
    linarith only [he,hl,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (by linarith : 0 ≤ L n)]
  let S := max s (Real.exp (Real.log n/20))
  have hm : Real.exp (Real.log n/20) ≤ S := le_max_right _ _
  have hp := lt_of_lt_of_le (Real.exp_pos _) hm
  have hu : S ≤ Real.exp (Real.log n - 1000000) := by
    refine max_le ?_ (Real.exp_le_exp.mpr (by linarith))
    rw [show Real.log n - 1000000 = -1000000 + Real.log n by ring, Real.exp_add, hexp]
    exact hs
  refine ⟨Real.log n - Real.log S, ?_, ?_, ?_, ?_⟩
  · linarith [(Real.log_le_iff_le_exp hp).mpr hu]
  · linarith [(Real.le_log_iff_exp_le hp).mpr hm]
  · rw [show Real.log n - (Real.log n - Real.log S) = Real.log S by ring, Real.exp_log hp]
    exact le_max_left _ _
  rw [show Real.log n - (Real.log n - Real.log S) = Real.log S by ring, Real.exp_log hp]
theorem L45_aux10 (hn : cutoff ≤ n) {s D : ℝ}
    (hd : 1000000 ≤ D) (hu : D ≤ 0.95*Real.log n)
    (hs : s ≤ Real.exp (Real.log n - D)) :
    let t := Real.log n - Real.log (L n) - D/8
    3*L n * Real.exp (3*L n/4 * Real.log 2 - t) ≤ 1 ∧
    s * Real.exp (1-t) ≤ 4*L n ∧
    n * Real.exp (D+100 - Real.log 2 * (2*L n - 21*Real.sqrt (L n))) +
    s * Real.exp (D+100 - Real.log 2 * (3*L n/2)) ≤ 1 := by
  obtain ⟨np,hl,he,hexp,hr,hlr,_⟩ := L45_aux8 hn
  have lp : 0 < L n := by linarith
  have hlog : 0.69 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnR : 1000000*Real.sqrt (L n) ≤ Real.log n := by
    have hl' : 10000000*Real.sqrt (L n) ≤ L n := by
      nlinarith only [hr,Real.sq_sqrt lp.le, Real.sqrt_nonneg (L n)]
    linarith only [he,hl',hr,mul_le_mul_of_nonneg_left hlog lp.le]
  have h2R := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Real.sqrt_nonneg (L n))
  have h3 : 3*L n ≤ Real.exp (2+Real.log (L n)) := by
    rw [Real.exp_add,Real.exp_log lp]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 2]) lp.le
  let t := Real.log n - Real.log (L n) - D/8
  change 3*L n * Real.exp (3*L n/4 * Real.log 2 - t) ≤ 1 ∧ s * Real.exp (1-t) ≤ 4*L n ∧ _
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) ?_
    rw [← Real.exp_add, Real.exp_le_one_iff]
    dsimp only [t]
    linarith
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    calc
      _ ≤ Real.exp (1 + Real.log (L n)) := Real.exp_le_exp.mpr (by dsimp [t]; linarith)
      _ ≤ _ := by
        rw [Real.exp_add, Real.exp_log lp]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) lp.le
  have hh : Real.exp (-1) + Real.exp (-1) ≤ 1 := by
    rw [Real.exp_neg, ← two_mul, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp 1])
  refine le_trans (add_le_add ?_ ?_) hh
  · nth_rw 1 [← hexp]
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith
theorem L45_aux11 (U V W : Block n) (h : Disjoint V W)
    (hu : (U.card : ℝ) < 3*L n)
    (hv : 3*L n ≤ 2*((U ∩ V).card : ℝ))
    (hw : 3*L n ≤ 2*((U ∩ W).card : ℝ)) : False := by
  have hj : Disjoint (U ∩ V) (U ∩ W) :=
    h.mono Finset.inter_subset_right Finset.inter_subset_right
  have ht : (U ∩ V) ∪ (U ∩ W) ⊆ U :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hh := Finset.card_le_card ht
  rw [Finset.card_union_of_disjoint hj] at hh
  have hr : ((U ∩ V).card : ℝ) + (U ∩ W).card ≤ U.card := by exact_mod_cast hh
  linarith
set_option maxHeartbeats 800000 in
theorem L45_aux12 (P Q : Fam n) (hp : disj P) (hq : disj Q)
    (hb : ∀ U ∈ P, (U.card : ℝ) < 3*L n)
    (hc : ∀ U ∈ Q, (U.card : ℝ) < 3*L n) :
    ∃ R ⊆ P, ∃ y : Block n → Block n,
      Set.InjOn y (R : Set (Block n)) ∧
      (∀ U ∈ R, y U ∈ Q ∧ 3*L n ≤ 2*((U ∩ y U).card : ℝ)) ∧
      (∀ V ∈ Q \ R.image y, ∀ U ∈ P, 2*((U ∩ V).card : ℝ) < 3*L n) ∧
      cores P Q = ∑ U ∈ R, ((U ∩ y U).card : ℝ) := by
  let rel := fun U V : Block n => 3*L n ≤ 2*((U ∩ V).card : ℝ)
  let R := P.filter fun U => ∃ V ∈ Q, rel U V
  have h : ∀ U : Block n, ∃ V : Block n, U ∈ R → V ∈ Q ∧ rel U V := by
    intro U
    by_cases hu : U ∈ R
    · obtain ⟨V,hv⟩ := (Finset.mem_filter.mp hu).2
      exact ⟨V,fun _ => hv⟩
    exact ⟨∅,fun hh => (hu hh).elim⟩
  choose y hy using h
  have hr : R ⊆ P := Finset.filter_subset _ _
  have hyu (U : Block n) (hu : U ∈ P) (V : Block n) (hv : V ∈ Q) (h : rel U V) :
      U ∈ R ∧ y U = V := by
    have hh : U ∈ R := Finset.mem_filter.mpr ⟨hu,V,hv,h⟩
    refine ⟨hh, ?_⟩
    by_contra hne
    exact L45_aux11 U (y U) V (hq (hy U hh).1 hv hne) (hb U hu) (hy U hh).2 h
  refine ⟨R,hr,y,?_,hy,?_,?_⟩
  · intro U hu W hw he
    have h1 := (hy U hu).2
    have h2 := (hy W hw).2
    unfold rel at h1 h2
    rw [Finset.inter_comm U] at h1
    rw [← he,Finset.inter_comm W] at h2
    by_contra hn
    exact L45_aux11 (y U) U W (hp (hr hu) (hr hw) hn) (hc _ (hy U hu).1) h1 h2
  · intro V hv U hu
    obtain ⟨hvq,hn⟩ := Finset.mem_sdiff.mp hv
    by_contra! h
    obtain ⟨h1,h2⟩ := hyu U hu V hvq h
    exact hn (Finset.mem_image.mpr ⟨U,h1,h2⟩)
  unfold cores
  rw [Finset.sum_product]
  change (∑ U ∈ P, ∑ V ∈ Q, if rel U V then ((U ∩ V).card : ℝ) else 0) =
    ∑ U ∈ P with ∃ V ∈ Q, rel U V, ((U ∩ y U).card : ℝ)
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro U hu
  by_cases h : ∃ V ∈ Q, rel U V
  · have hr' : U ∈ R := Finset.mem_filter.mpr ⟨hu,h⟩
    rw [if_pos h, Finset.sum_eq_single_of_mem (y U) (hy U hr').1, if_pos (hy U hr').2]
    intro V hv hne
    exact if_neg fun hh => hne (hyu U hu V hv hh).2.symm
  rw [if_neg h]
  exact Finset.sum_eq_zero fun V hv => if_neg fun hh => h ⟨V,hv,hh⟩
theorem L45_aux13 {P : Fam n} (hp : disj P) :
    ((unionV P).card : ℝ) = ∑ U ∈ P, (U.card : ℝ) := by
  have hj : (P : Set (Block n)).PairwiseDisjoint id := hp
  unfold unionV
  rw [Finset.card_biUnion hj, Nat.cast_sum]
  rfl
theorem L45_aux14 {Q : Fam n} (ha : admissS H Q)
    (V : Block n) (hv : V ∈ Q) : Disjoint (pairs V) (inside H) := by
  apply Finset.disjoint_left.mpr
  intro Z hz hh
  obtain ⟨U,hu,hzu⟩ := Finset.mem_biUnion.mp hh
  have hm : U ∈ component H U :=
    Finset.mem_filter.mpr ⟨hu,Relation.ReflTransGen.refl⟩
  have hs : Z ⊆ V ∩ unionV (component H U) := by
    intro i hi
    exact Finset.mem_inter.mpr ⟨(Finset.mem_powersetCard.mp hz).1 hi,
      Finset.mem_biUnion.mpr ⟨U,hm,(Finset.mem_powersetCard.mp hzu).1 hi⟩⟩
  have h := (Finset.card_le_card hs).trans ((ha V hv).2 U hu)
  rw [(Finset.mem_powersetCard.mp hz).2] at h
  omega
theorem L45_aux15 (P Q : Fam n) (hq : disj Q) (ha : admissS H Q) :
    agreeCost H P Q = Real.exp (∑ V ∈ Q, Real.log 2 *
      (((pairs V ∩ inside P).card : ℝ) - d V.card)) := by
  let F := fun V : Block n => pairs V \ inside P
  have he : inside Q \ (inside P ∪ inside H) = Q.biUnion F := by
    ext Z
    constructor
    · intro hz
      obtain ⟨hzq,hz'⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨V,hv,hzv⟩ := Finset.mem_biUnion.mp hzq
      exact Finset.mem_biUnion.mpr ⟨V,hv, Finset.mem_sdiff.mpr
        ⟨hzv,fun h => hz' (Finset.mem_union.mpr (Or.inl h))⟩⟩
    intro hz
    obtain ⟨V,hv,hzv⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hz',hn⟩ := Finset.mem_sdiff.mp hzv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨V,hv,hz'⟩, ?_⟩
    intro h
    exact (Finset.mem_union.mp h).elim hn
      (Finset.disjoint_left.mp (L45_aux14 ha V hv) hz')
  have hj : (Q : Set (Block n)).PairwiseDisjoint F := by
    intro V hv U hu hne
    apply Finset.disjoint_left.mpr
    intro Z hz hz'
    obtain ⟨hzv,h2⟩ := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hz).1
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
    exact Finset.disjoint_left.mp (hq hv hu hne) (hzv hi)
      ((Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hz').1).1 hi)
  have heq : ∑ V ∈ Q, Real.log 2 * (((pairs V ∩ inside P).card : ℝ) - d V.card) =
      0 - ((Q.biUnion F).card : ℝ) * Real.log 2 := by
    rw [Finset.card_biUnion hj,Nat.cast_sum,Finset.sum_mul,zero_sub,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro V _
    have h := Finset.card_sdiff_add_card_inter (pairs V) (inside P)
    have ht : ((F V).card : ℝ) + (pairs V ∩ inside P).card = (pairs V).card := by
      exact_mod_cast h
    unfold d
    rw [show (pairs V).card = V.card.choose 2 from Finset.card_powersetCard _ _] at ht
    rw [← ht]
    ring
  unfold agreeCost pwr
  rw [he,heq,Real.exp_sub,Real.exp_zero,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
theorem L45_aux16 {P : Fam n} (hp : disj P) (U : Block n) (hu : U ∈ P)
    (V : Block n) :
    Real.log 2 * (((pairs V ∩ inside P).card : ℝ) - d V.card) ≤
      -Real.log 2 * (U ∩ V).card * (V \ U).card := by
  have ht : pairs V ∩ inside P ⊆ pairs (U ∩ V) ∪ pairs (V \ U) := by
    intro Z hz
    obtain ⟨hv,hp'⟩ := Finset.mem_inter.mp hz
    obtain ⟨W,hw,hzw⟩ := Finset.mem_biUnion.mp hp'
    obtain ⟨hzv,h2⟩ := Finset.mem_powersetCard.mp hv
    have hs := (Finset.mem_powersetCard.mp hzw).1
    apply Finset.mem_union.mpr
    by_cases he : W = U
    · subst W
      exact Or.inl (Finset.mem_powersetCard.mpr
        ⟨fun i hi => Finset.mem_inter.mpr ⟨hs hi,hzv hi⟩,h2⟩)
    exact Or.inr (Finset.mem_powersetCard.mpr
      ⟨fun i hi => Finset.mem_sdiff.mpr
        ⟨hzv hi,Finset.disjoint_left.mp (hp hw hu he) (hs hi)⟩,h2⟩)
  have h := (Finset.card_le_card ht).trans (Finset.card_union_le _ _)
  have hh : ((pairs V ∩ inside P).card : ℝ) ≤ d (U ∩ V).card + d (V \ U).card := by
    unfold d
    rw [show (pairs (U ∩ V)).card = (U ∩ V).card.choose 2 from Finset.card_powersetCard _ _,
      show (pairs (V \ U)).card = (V \ U).card.choose 2 from Finset.card_powersetCard _ _] at h
    exact_mod_cast h
  have he : ((V \ U).card : ℝ) + (U ∩ V).card = V.card := by
    rw [Finset.inter_comm U]
    exact_mod_cast Finset.card_sdiff_add_card_inter V U
  calc
    _ ≤ Real.log 2 * (d (U ∩ V).card + d (V \ U).card - d V.card) :=
      mul_le_mul_of_nonneg_left (by linarith only [hh]) (by linarith [Real.log_two_gt_d9])
    _ = _ := by
      simp only [d,Nat.cast_choose_two]
      rw [← he]
      ring
theorem L45_aux17 {α β : Type} (E : Finset α) (T : Finset β) (f : α → ℝ)
    (w : β → ℝ) (a b : ℝ)
    (hE : (∑ x ∈ E, Real.exp (f x)) ≤ Real.exp a)
    (hT : (∑ y ∈ T, Real.exp (w y)) ≤ Real.exp b) :
    (∑ z ∈ E ×ˢ T, Real.exp (f z.1 + w z.2)) ≤ Real.exp (a+b) := by
  rw [Real.exp_add,Finset.sum_product]
  simp only [Real.exp_add,← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_mul hE hT (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (Real.exp_pos _).le
set_option maxHeartbeats 800000 in
theorem L45_aux18 {α β γ : Type} [DecidableEq β] (E : Finset α) (f : α → ℝ)
    (T : Finset β) (w : β → ℝ) (ok : β → Prop)
    (Y : β → Finset γ) (v : β → γ → ℝ) (dec : β → γ → α) (a b c : ℝ)
    (hw : (∑ t ∈ T, Real.exp (w t)) ≤ Real.exp a)
    (hv : ∀ t ∈ T, ok t → (∑ y ∈ Y t, Real.exp (v t y)) ≤ Real.exp b)
    (he : ∀ x ∈ E, ∃ t ∈ T, ok t ∧
      ∃ y ∈ Y t, dec t y = x ∧ f x ≤ w t + v t y + c) :
    (∑ x ∈ E, Real.exp (f x)) ≤ Real.exp (a+(b+c)) := by
  by_cases h : E.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
    exact (Real.exp_pos _).le
  obtain ⟨x,hx⟩ := h
  obtain ⟨t,_,_,y,_⟩ := he x hx
  have hi : ∀ x, ∃ t y, x ∈ E →
      (t ∈ T ∧ ok t) ∧ y ∈ Y t ∧ dec t y = x ∧ f x ≤ w t + v t y + c := by
    intro i
    by_cases h : i ∈ E
    · obtain ⟨s,h1,h2,z,h3,h4,h5⟩ := he i h
      exact ⟨s,z,fun _ => ⟨⟨h1,h2⟩,h3,h4,h5⟩⟩
    exact ⟨t,y,fun h' => (h h').elim⟩
  choose p q hp using hi
  refine L45_aux3 E f (T.filter ok) p w _ _ (fun i hi =>
    Finset.mem_filter.mpr (hp i hi).1) ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)).trans hw) ?_
  intro j hj
  obtain ⟨hj1,hj2⟩ := Finset.mem_filter.mp hj
  have hq (i : α) (hi : i ∈ E ∧ p i = j) :
      q i ∈ Y j ∧ dec j (q i) = i ∧ f i ≤ w j + v j (q i) + c := by
    rw [← hi.2]
    exact (hp i hi.1).2
  apply L45_aux4 _ _ (Y j) q (fun z => v j z + c)
  · exact fun i hi => (hq i (Finset.mem_filter.mp hi)).1
  · intro i hi i' hi' eq
    have h1 := (hq i (Finset.mem_filter.mp hi)).2.1
    rw [eq,(hq i' (Finset.mem_filter.mp hi')).2.1] at h1
    exact h1.symm
  · intro i hi
    linarith only [(hq i (Finset.mem_filter.mp hi)).2.2]
  simp only [Real.exp_add,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hv j hj1 hj2) (Real.exp_pos _).le
theorem L45_aux19 (P : Fam n) (hp : disj P) (X : Block n) :
    (∑ U ∈ P, ((U ∩ X).card : ℝ)) ≤ X.card := by
  have hj : (P : Set (Block n)).PairwiseDisjoint (fun U => U ∩ X) :=
    fun _ hu _ hw hne => (hp hu hw hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have ht : P.biUnion (fun U => U ∩ X) ⊆ X :=
    Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right
  have h := Finset.card_le_card ht
  rw [Finset.card_biUnion hj] at h
  exact_mod_cast h
set_option maxHeartbeats 800000 in
theorem L45_aux20 (hn : cutoff ≤ n) {s D : ℝ}
    (hd : 1000000 ≤ D) (hu : D ≤ 0.95*Real.log n)
    (hs : s ≤ Real.exp (Real.log n - D))
    (R : Fam n) (W X : Block n) (hp : disj R) (hr : R.card ≤ n)
    (hw : (W.card : ℝ) = s) (hx : (X.card : ℝ) ≤ s)
    (hsize : ∀ U ∈ R, 2*L n - 20*Real.sqrt (L n) ≤ (U.card : ℝ))
    (hcore : ∀ U ∈ R, 3*L n ≤ 2*((U \ X).card : ℝ)) :
    (∑ G ∈ (R ×ˢ W).powerset, Real.exp
      (∑ p ∈ G, (D+100 - Real.log 2 * (p.1 \ X).card))) ≤ Real.exp s := by
  let w := fun U : Block n => D+100 - Real.log 2 * (U \ X).card
  let a := Real.exp (D+100 - Real.log 2 * (2*L n - 21*Real.sqrt (L n)))
  let b := Real.exp (D+100 - Real.log 2 * (3*L n/2))
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hl : 0 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hs1 : 1 ≤ Real.sqrt (L n) := by linarith only [(L45_aux8 hn).2.2.2.2.1]
  have hh (U : Block n) (h : U ∈ R) :
      Real.exp (w U) ≤ a + ((U ∩ X).card : ℝ) * b := by
    have he : ((U \ X).card : ℝ) + (U ∩ X).card = U.card := by
      exact_mod_cast Finset.card_sdiff_add_card_inter U X
    by_cases hh : ((U ∩ X).card : ℝ) ≤ Real.sqrt (L n)
    · have hh' : 2*L n - 21*Real.sqrt (L n) ≤ ((U \ X).card : ℝ) := by
        linarith only [he,hh,hsize U h]
      have h1 : Real.exp (w U) ≤ a := by
        apply Real.exp_le_exp.mpr
        dsimp only [w]
        linarith only [mul_le_mul_of_nonneg_left hh' hl]
      linarith only [h1,mul_nonneg (Nat.cast_nonneg (α := ℝ) (U ∩ X).card) hb]
    have h1 : Real.exp (w U) ≤ b := by
      apply Real.exp_le_exp.mpr
      dsimp only [w]
      linarith only [mul_le_mul_of_nonneg_left (hcore U h) hl]
    have h2 : 1 ≤ ((U ∩ X).card : ℝ) := by linarith only [hh,hs1]
    linarith only [ha,h1,mul_le_mul_of_nonneg_right h2 hb]
  have ht : (∑ U ∈ R, Real.exp (w U)) ≤ 1 := by
    refine le_trans (Finset.sum_le_sum hh) ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul]
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) ha)
      (mul_le_mul_of_nonneg_right ((L45_aux19 R hp X).trans hx) hb))
      (L45_aux10 hn hd hu hs).2.2
  refine (L45_aux1 (R ×ˢ W) (fun p => w p.1)).trans (Real.exp_le_exp.mpr ?_)
  rw [Finset.sum_product]
  simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  rw [← hw]
  exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans (by simp)
set_option maxHeartbeats 600000 in
theorem L45_aux21 (hn : cutoff ≤ n) {D c v : ℝ} (hd : 1000000 ≤ D)
    (hc : g n - 6 ≤ c) (hv : L n ≤ v) (hu : v ≤ c) (hb : v ≤ 3*L n) :
    (Real.log n - Real.log (L n) - D/8)*v + 4*L n - Real.log 2*(v*(v-1)/2) ≤
      -(100+D/20)*v + L n * Real.exp (-D-6100) * Real.exp (40*(c-v)) := by
  obtain ⟨_,hl,he,_⟩ := L45_aux8 hn
  have h0 : 0 ≤ v := by linarith only [hl,hv]
  have hp : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hg : Real.log n - Real.log (L n) = Real.log 2 * (g n/2+1) := by
    unfold g
    rw [he]
    field_simp
    ring
  have h1 : Real.log n - Real.log (L n) - Real.log 2 * ((v-1)/2) ≤ 8+(c-v) := by
    linarith only [hg,hu,Real.log_two_lt_d9,
      mul_le_mul_of_nonneg_left hc hp.le,
      mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (sub_nonneg.mpr hu)]
  have h2 := Real.add_one_le_exp (-D-6100 + 40*(c-v))
  rw [Real.exp_add] at h2
  have h3 : 0 ≤ Real.exp (-D-6100) * Real.exp (40*(c-v)) := by positivity
  have h4 : v ≤ 40*L n := by linarith only [hb,hl]
  linarith only [mul_le_mul_of_nonneg_right h1 h0, hv, h0,
    mul_le_mul_of_nonneg_left h2 h0, mul_le_mul_of_nonneg_right h4 h3,
    mul_le_mul_of_nonneg_right hd h0]
theorem L45_aux22 (I : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (f : ℕ → ℕ) (b : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (hf : ∀ i ∈ I, p i → f i ∈ I)
    (hi : ∀ i ∈ I, p i → ∀ j ∈ I, p j → f i = f j → i = j) :
    (∑ i ∈ I, if p i then b (f i) else 0) ≤ ∑ i ∈ I, b i := by
  have hs : (I.filter p).image f ⊆ I := Finset.image_subset_iff.mpr
    (fun i h => hf i (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
  have hj : Set.InjOn f (I.filter p : Set ℕ) := by
    intro i h j k
    exact hi i (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
      j (Finset.mem_filter.mp k).1 (Finset.mem_filter.mp k).2
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hb i))
  rw [Finset.sum_image hj,Finset.sum_filter]
theorem L45_aux23 (c : ℕ) (K z : ℝ) (i : ℕ) :
    |K * distSize c z (i+1)| * ((i:ℝ)+1) =
      |K * distSize c z i| * |z| * Real.exp (-(i:ℝ)*Real.log 2) := by
  have hpow : (2:ℝ)^(-d (i+1)) =
      (2:ℝ)^(-d i) * Real.exp (-(i:ℝ)*Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),← Real.exp_add]
    congr 1
    simp only [d,Nat.cast_choose_two,Nat.cast_add,Nat.cast_one]
    ring
  have hwt : wt z (i+1)*((i:ℝ)+1) = wt z i * z * Real.exp (-(i:ℝ)*Real.log 2) := by
    unfold wt
    rw [pow_succ,hpow,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have h1 : (i:ℝ)+1 ≠ 0 := by positivity
    have h2 : (i.factorial:ℝ) ≠ 0 := by positivity
    field_simp
  have hd : K * distSize c z (i+1) * ((i:ℝ)+1) =
      K * distSize c z i * z * Real.exp (-(i:ℝ)*Real.log 2) := by
    unfold distSize
    rw [mul_assoc,div_mul_eq_mul_div,hwt]
    ring
  have ha := congrArg abs hd
  simpa only [abs_mul,abs_of_nonneg (show 0 ≤ (i:ℝ)+1 by positivity),
    abs_of_nonneg (Real.exp_pos _).le] using ha
set_option maxHeartbeats 1200000 in
theorem L45_aux24 (c : ℕ) (b f : ℕ → ℝ) (K w : ℝ)
    (hc : 100 ≤ (c:ℝ)) (hk : 0 < K)
    (hb : ∀ i, 0 ≤ b i) (hf : ∀ i, 0 ≤ f i)
    (hr : ∀ i, b (i+1)*((i:ℝ)+1) = b i*w*Real.exp (-(i:ℝ)*Real.log 2))
    (hkf : (∑ i ∈ Finset.Icc 1 c, f i) = K)
    (hd : (∑ i ∈ Finset.Icc 1 c, ((c:ℝ)-i)*f i) ≤ 7*K)
    (herr : (∑ i ∈ Finset.Icc 1 c, |f i - b i|) ≤ K/8) :
    (∑ i ∈ Finset.Icc 1 c, b i) ≤ 2*K ∧
      c*Real.exp (Real.log 2*(c-50:ℝ)) ≤ w := by
  let I := Finset.Icc 1 c
  have hsum : (∑ i ∈ I,b i) ≤ 2*K := by
    have h := Finset.sum_le_sum (s := I) fun i _ =>
      (show b i ≤ f i + |f i-b i| by linarith only [neg_le_abs (f i-b i)])
    rw [Finset.sum_add_distrib] at h
    dsimp only [I] at h ⊢
    linarith only [hkf,h,herr,hk]
  refine ⟨hsum,?_⟩
  by_contra! hsmall
  have hcn : 100 ≤ c := by exact_mod_cast hc
  have h2 := Real.log_two_gt_d9
  have hs (i : ℕ) (hi : i ∈ I) (hu : c < i + 32) :
      b i ≤ b (i-1)/16 := by
    obtain ⟨hi1,hi2⟩ := Finset.mem_Icc.mp hi
    cases i with
    | zero => omega
    | succ j =>
      have hj : (c:ℝ) ≤ (j:ℝ)+32 := by exact_mod_cast (by omega : c ≤ j+32)
      have hhalf : (c:ℝ) ≤ 2*((j:ℝ)+1) := by linarith
      have he : Real.exp (Real.log 2*((c:ℝ)-50) + -(j:ℝ)*Real.log 2) ≤ 1/32 := by
        have he' : Real.log 2*((c:ℝ)-50) + -(j:ℝ)*Real.log 2 ≤ -6 := by
          linarith only [mul_le_mul_of_nonneg_left hj
            (by linarith : 0 ≤ Real.log 2),h2]
        refine (Real.exp_le_exp.mpr he').trans ?_
        rw [Real.exp_neg,inv_eq_one_div]
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        rw [show (6:ℝ) = 3+3 by norm_num,Real.exp_add]
        have h3 := Real.add_one_le_exp 3
        have h4 : 6 ≤ Real.exp 3 := by
          rw [show (3:ℝ) = 1+2 by norm_num,Real.exp_add]
          nlinarith only [Real.add_one_le_exp 1,Real.add_one_le_exp 2]
        nlinarith only [h4]
      have hw : w * Real.exp (-(j:ℝ)*Real.log 2) ≤ ((j:ℝ)+1)/16 := by
        refine (mul_le_mul_of_nonneg_right hsmall.le (Real.exp_pos _).le).trans ?_
        rw [mul_assoc,← Real.exp_add]
        linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) c),hhalf]
      change b (j+1) ≤ b j/16
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (j:ℝ)+1)
      rw [hr]
      linarith only [mul_le_mul_of_nonneg_left hw (hb j)]
  have hi := L45_aux22 I (fun i => c < i+32) (fun i => i-1) b hb
    (by intro i hi h; rw [Finset.mem_Icc] at hi ⊢; omega)
    (by intro i hi h j hj h' he; rw [Finset.mem_Icc] at hi hj; omega)
  have hpoint (i : ℕ) (h : i ∈ I) :
      f i ≤ |f i - b i| + ((c:ℝ)-i)*f i/32 +
        (if c < i+32 then b (i-1) else 0)/16 := by
    have hc' : (i:ℝ) ≤ c := Nat.cast_le.mpr (Finset.mem_Icc.mp h).2
    split
    · rename_i hu
      linarith only [le_abs_self (f i-b i),hs i h hu,mul_nonneg (sub_nonneg.mpr hc') (hf i)]
    · rename_i hu
      have hh : (i:ℝ)+32 ≤ (c:ℝ) := by exact_mod_cast (by omega : i+32 ≤ c)
      linarith only [abs_nonneg (f i-b i),mul_le_mul_of_nonneg_right hh (hf i)]
  have h := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.sum_div] at h
  dsimp only [I] at h hi hsum
  linarith only [hi,h,herr,hkf,hd,hsum,hk]
set_option maxHeartbeats 800000 in
theorem L45_aux25 (c : ℕ) (b : ℕ → ℝ) (w : ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (hr : ∀ i, b (i+1)*((i:ℝ)+1) = b i*w*Real.exp (-(i:ℝ)*Real.log 2))
    (hw : c*Real.exp (Real.log 2*(c-50:ℝ)) ≤ w)
    (i : ℕ) (hi : i+64 ≤ c) :
    b i * Real.exp (40*((c:ℝ)-i)) ≤ Real.exp 6000 * b (i+64) := by
  let t := Real.log 2*((c:ℝ)-i-114)
  have h2 := Real.log_two_gt_d9
  have h2p : 0 ≤ Real.log 2 := by linarith
  have hh : ∀ j : ℕ, j ≤ 64 → b i*Real.exp ((j:ℝ)*t) ≤ b (i+j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : (j:ℝ) ≤ 64 := by exact_mod_cast (by omega : j ≤ 64)
      have hjs : ((i+j:ℕ):ℝ)+1 ≤ c := by exact_mod_cast (by omega : i+j+1 ≤ c)
      have he : Real.exp t ≤
          Real.exp (Real.log 2*((c:ℝ)-50) + -((i+j:ℕ):ℝ)*Real.log 2) := by
        apply Real.exp_le_exp.mpr
        dsimp only [t]
        rw [Nat.cast_add]
        linarith only [mul_le_mul_of_nonneg_left hj' h2p]
      rw [Real.exp_add] at he
      have ht : Real.exp t * (((i+j:ℕ):ℝ)+1) ≤
          w * Real.exp (-((i+j:ℕ):ℝ)*Real.log 2) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
        rw [mul_comm (Real.exp t),mul_assoc]
        exact mul_le_mul hjs he (Real.exp_pos _).le (Nat.cast_nonneg _)
      rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_pos _).le) ?_
      apply le_of_mul_le_mul_right _ (by positivity : 0 < ((i+j:ℕ):ℝ)+1)
      rw [show i + j.succ = (i+j)+1 by omega,hr]
      linarith only [mul_le_mul_of_nonneg_left ht (hb (i+j))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh 64 le_rfl) (Real.exp_pos _).le)
  rw [mul_comm (Real.exp 6000),mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (hb i)
  apply Real.exp_le_exp.mpr
  dsimp only [t]
  rw [Nat.cast_ofNat]
  have hci : (i:ℝ) ≤ c := Nat.cast_le.mpr (by omega)
  linarith only [hci,Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_right h2.le (sub_nonneg.mpr hci)]
set_option maxHeartbeats 900000 in
theorem L45_aux26 (c : ℕ) (b f : ℕ → ℝ) (K w Y : ℝ)
    (hc : 100 ≤ (c:ℝ)) (hk : 0 < K)
    (hb : ∀ i, 0 ≤ b i) (hf : ∀ i, 0 ≤ f i)
    (hr : ∀ i, b (i+1)*((i:ℝ)+1) = b i*w*Real.exp (-(i:ℝ)*Real.log 2))
    (hkf : (∑ i ∈ Finset.Icc 1 c, f i) = K)
    (hd : (∑ i ∈ Finset.Icc 1 c, ((c:ℝ)-i)*f i) ≤ 7*K)
    (herr : (∑ i ∈ Finset.Icc 1 c, |f i - b i|) ≤ K/8)
    (hsup : ∀ i ∈ Finset.Icc 1 c, 0 < f i → 40*((c:ℝ)-i) ≤ Y)
    (hy : Real.exp Y * (∑ i ∈ Finset.Icc 1 c, |f i - b i|) ≤ K) :
    (∑ i ∈ Finset.Icc 1 c, f i * Real.exp (40*((c:ℝ)-i))) ≤ Real.exp 6002 * K := by
  obtain ⟨hs,hw⟩ := L45_aux24 c b f K w hc hk hb hf hr hkf hd herr
  let I := Finset.Icc 1 c
  have hi := L45_aux22 I (fun i => i+64 ≤ c) (fun i => i+64) b hb
    (by intro i hi h; rw [Finset.mem_Icc] at hi ⊢; omega)
    (by intro i _ _ j _ _ he; omega)
  have hpt (i : ℕ) (h : i ∈ I) :
      f i * Real.exp (40*((c:ℝ)-i)) ≤ Real.exp Y * |f i-b i| +
        Real.exp 6000 * (b i + (if i+64 ≤ c then b (i+64) else 0)) := by
    have h0 : 0 ≤ (if i+64 ≤ c then b (i+64) else 0) := by split <;> simp [hb]
    by_cases hfi : 0 < f i
    case neg =>
      refine le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hfi) (Real.exp_pos _).le) ?_
      exact add_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (add_nonneg (hb i) h0))
    have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsup i h hfi))
      (abs_nonneg (f i - b i))
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self (f i - b i))
      (Real.exp_pos (40*((c:ℝ)-i))).le
    by_cases hu : i+64 ≤ c
    · rw [if_pos hu]
      linarith only [h1,h2,L45_aux25 c b w hb hr hw i hu,
        mul_nonneg (Real.exp_pos 6000).le (hb i)]
    rw [if_neg hu]
    have hci : (c:ℝ) ≤ (i:ℝ)+64 := by exact_mod_cast (by omega : c ≤ i+64)
    have he : Real.exp (40*((c:ℝ)-i)) ≤ Real.exp 6000 :=
      Real.exp_le_exp.mpr (by linarith only [hci])
    linarith only [h1,h2,mul_le_mul_of_nonneg_left he (hb i)]
  have h := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib] at h
  dsimp only [I] at h hi
  have he : 5 * Real.exp 6000 ≤ Real.exp 6002 := by
    rw [show (6002:ℝ) = 2+6000 by norm_num, Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_gt_d9]
  have ht : 1 ≤ Real.exp 6000 := Real.one_le_exp_iff.mpr (by norm_num)
  linarith only [h,hy,mul_le_mul_of_nonneg_right he hk.le,mul_le_mul_of_nonneg_right ht hk.le,
    mul_le_mul_of_nonneg_left hi (Real.exp_pos 6000).le,
    mul_le_mul_of_nonneg_left hs (Real.exp_pos 6000).le]
set_option maxHeartbeats 800000 in
theorem L45_aux27 (hn : cutoff ≤ n) :
    3000 * L n ^ 5 * Real.exp (840 * Real.sqrt (L n)) ≤
      Real.exp (0.004 * Real.log n) ∧
    Real.exp (0.004 * Real.log n) * Real.exp (0.996 * Real.log n) = n ∧
    L n ≤ 2*L n - 20*Real.sqrt (L n) ∧
    L n ≤ g n - 6 := by
  obtain ⟨np,hl,he,hexp,hr,hlr,hg,_⟩ := L45_aux8 hn
  have lp : 0 < L n := by linarith
  have hrl : 10000000*Real.sqrt (L n) ≤ L n := by
    nlinarith only [hr,Real.sq_sqrt lp.le, Real.sqrt_nonneg (L n)]
  have hN : 1000000*Real.sqrt (L n) ≤ Real.log n := by
    linarith only [he,hrl,hr,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le lp.le]
  refine ⟨?_,?_,by linarith,by linarith⟩
  · have h3 : 3000 ≤ Real.exp 3000 := by linarith [Real.add_one_le_exp 3000]
    have h5 : L n^5 = Real.exp (5 * Real.log (L n)) := by
      simpa only [Nat.cast_ofNat, Real.exp_log lp] using (Real.exp_nat_mul (Real.log (L n)) 5).symm
    rw [h5]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
      (Real.exp_pos _).le) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add,← Real.exp_add, Real.exp_le_exp]
    linarith
  rw [← Real.exp_add,show (0.004:ℝ) * Real.log n + 0.996 * Real.log n = Real.log n by ring,hexp]
set_option maxHeartbeats 1000000 in
theorem L45_aux28 (hn : cutoff ≤ n) (h : Sparse n A x)
    (hj : (j:ℝ) ≤ 2 * nu n A) :
    1000*L n^2*((j:ℝ)+1) ≤ n ∧ (A:ℝ) ≤ 3*L n ∧
    g n - 6 ≤ ((A-1:ℕ):ℝ) ∧ ((A-1:ℕ):ℝ) ≤ g n + 5 ∧ L n ≤ (A:ℝ)-1100 := by
  obtain ⟨np,hl,he,hexp,hr,hlr,hg,hg'⟩ := L45_aux8 hn
  obtain ⟨h5,h1,h2,h3⟩ := L45_aux27 hn
  obtain ⟨ha,hnu,_,hx⟩ := h
  rw [abs_le] at ha
  have hA : 1 ≤ A := by
    have : 1 ≤ (A:ℝ) := by linarith
    exact_mod_cast this
  have hR : 10000000*Real.sqrt (L n) ≤ L n := by
    nlinarith only [hr,Real.sq_sqrt (by linarith : 0 ≤ L n), Real.sqrt_nonneg (L n)]
  rw [Nat.cast_sub hA,Nat.cast_one]
  refine ⟨?_, by linarith,by linarith,by linarith,by linarith⟩
  have hN : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have hnu' : nu n A ≤ Real.exp (0.996 * Real.log n) := by
    rw [hnu,powN,Real.rpow_def_of_pos np]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hx hN]
  have hj' : (j:ℝ)+1 ≤ 3*Real.exp (0.996 * Real.log n) := by
    linarith only [hj,hnu', Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 0.996 * Real.log n)]
  have hsmall : 3000 * L n ^ 2 ≤ Real.exp (0.004 * Real.log n) := by
    have hpow : L n ^ 2 ≤ L n ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have he' : 1 ≤ Real.exp (840 * Real.sqrt (L n)) := Real.one_le_exp_iff.mpr (by positivity)
    refine le_trans ?_ h5
    linarith only [hpow,mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 3000 * L n ^ 5)]
  refine le_trans (mul_le_mul_of_nonneg_left hj' (by positivity)) ?_
  linarith only [h1,mul_le_mul_of_nonneg_right hsmall (Real.exp_pos (0.996*Real.log n)).le]
set_option maxHeartbeats 1200000 in
theorem L45_aux29 (hn : cutoff ≤ n) (h : Sparse n A x)
    (hj : (j:ℝ) ≤ 2 * nu n A) (hk : Base n k) :
    0 < (↑(k-j:ℕ):ℝ) ∧ (↑(k-j:ℕ):ℝ)*L n ≤ n ∧
    g n - 2 ≤ (↑(n-A*j:ℕ):ℝ)/(↑(k-j:ℕ):ℝ) ∧
    (L n)^4 ≤ (↑(k-j:ℕ):ℝ)/8 ∧
    Real.exp (840 * Real.sqrt (L n)) * L n^4 ≤ (↑(k-j:ℕ):ℝ) := by
  obtain ⟨np,hl,he,hexp,hr,hlr,hg,hg'⟩ := L45_aux8 hn
  obtain ⟨h5,h1,h2,h3⟩ := L45_aux27 hn
  obtain ⟨hj',ha,hc,hc',ha'⟩ := L45_aux28 hn h hj
  have lp : 0 < L n := by linarith
  have hA : (A:ℝ) ≤ g n + 5 := by linarith only [(abs_le.mp h.1).2]
  obtain ⟨_,_,hwin⟩ := hk
  rw [Nat.cast_add,Nat.cast_one,abs_le] at hwin
  have hsq : 1 / Real.sqrt (L n) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have kp : 0 < (k:ℝ)+1 := by positivity
  have hn1 : (g n-1)*((k:ℝ)+1) ≤ n := (le_div_iff₀ kp).mp (by linarith)
  have hn2 : (n:ℝ) ≤ 3*L n*((k:ℝ)+1) := (div_le_iff₀ kp).mp (by linarith)
  have hl1 : 1 ≤ L n := by linarith
  have hjk : 300*L n*((j:ℝ)+1) ≤ (k:ℝ)+1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3 * L n)
    linarith only [hj',hn2,np]
  have hL := mul_le_mul_of_nonneg_left hl1 (by positivity : 0 ≤ (j:ℝ)+1)
  have hjk' : j < k := by
    have : (j:ℝ) < k := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact_mod_cast this
  have haj : A*j ≤ n := by
    have h6 := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) j)
    have h9 : 1 ≤ g n-1 := by linarith
    have : (A:ℝ)*j ≤ n := by
      linarith only [hn1,h6,hjk,lp,mul_le_mul_of_nonneg_right h9 kp.le]
    exact_mod_cast this
  rw [Nat.cast_sub hjk'.le,Nat.cast_sub haj,Nat.cast_mul]
  have kp' : 0 < (k:ℝ)-j := by linarith only [(Nat.cast_lt.mpr hjk' : (j:ℝ) < k)]
  have hM : g n - 2 ≤ ((n:ℝ) - A*j)/((k:ℝ)-j) := by
    apply (le_div_iff₀ kp').mpr
    linarith only [hn1,hjk,hL,h3,lp,hl,Nat.cast_nonneg (α := ℝ) j,
      mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) j)]
  have hkL : ((k:ℝ)-j)*L n ≤ n := by
    have hf := (le_div_iff₀ kp').mp hM
    linarith only [hf,mul_le_mul_of_nonneg_right h3 kp'.le,
      kp',mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (Nat.cast_nonneg (α := ℝ) j)]
  have hbig : (n:ℝ) ≤ 4*L n*((k:ℝ)-j) := by
    have hm := mul_le_mul_of_nonneg_left hL lp.le
    linarith only [hn2,hj',np,hm]
  have he0 : Real.exp (0.004 * Real.log n) ≤ n := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hexp.le
    linarith only [Real.log_natCast_nonneg n]
  have hbig' : 8 * (Real.exp (840 * Real.sqrt (L n)) * L n^4) ≤ (k:ℝ)-j := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * L n)
    linarith only [h5,he0,hbig,np]
  have he' : 1 ≤ Real.exp (840 * Real.sqrt (L n)) := Real.one_le_exp_iff.mpr (by positivity)
  refine ⟨kp',hkL,hM,?_,?_⟩
  · linarith only [hbig',mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ L n^4)]
  linarith only [hbig',kp']
set_option maxHeartbeats 1200000 in
theorem L45_aux30 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) :
    let c := A-1
    let K := k-j
    (K:ℝ)*L n ≤ n ∧
    (∀ i ∈ Finset.Icc 1 c, 0 < r i →
      2*L n - 20*Real.sqrt (L n) ≤ (i:ℝ) ∧ (i:ℝ) < 3*L n) ∧
    (∑ i ∈ Finset.Icc 1 c, (r i:ℝ) * Real.exp (40*((c:ℝ)-i))) ≤
      Real.exp 6002 * K := by
  have hj : j ≤ H.card := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp u.hj).1
    omega
  have hj' := (Nat.cast_le.mpr hj).trans u.ht.1.1
  obtain ⟨np,hl,he,hexp,hr,hlr,hg,hg'⟩ := L45_aux8 hn
  obtain ⟨_,_,_,hg6⟩ := L45_aux27 hn
  obtain ⟨_,ha,hc,hc',_⟩ := L45_aux28 hn h hj'
  obtain ⟨hK,hKL,hm,h4,hY⟩ := L45_aux29 hn h hj' u.hk
  let c := A-1
  let K := k-j
  let M := n-A*j
  let z := zeta M K c
  let b := fun i => |(K:ℝ) * distSize c z i|
  let f := fun i => (r i:ℝ)
  let I := Finset.Icc 1 c
  change g n - 6 ≤ (c:ℝ) at hc
  change (c:ℝ) ≤ g n + 5 at hc'
  change g n - 2 ≤ (M:ℝ)/K at hm
  have hk : (0:ℝ) < K := hK
  obtain ⟨hkf,hMf,hsize,_,herr⟩ := u.profile.1
  have hsz (i : ℕ) (hi : i ∈ I) (hri : 0 < r i) :
      2*L n - 20*Real.sqrt (L n) ≤ (i:ℝ) ∧ (i:ℝ) < 3*L n := by
    have hs : -(10*Real.sqrt (L n)) ≤ (i:ℝ) - M/(K:ℝ) := (abs_le.mp (hsize i hi hri)).1
    have hi' : (i:ℝ) ≤ c := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2
    constructor <;> linarith only [hs,hm,hg,hr,hg',hc',hi',hl]
  refine ⟨hKL,hsz,?_⟩
  have hf : (∑ i ∈ I, f i) = (K:ℝ) := by
    dsimp only [I,f,K,c]
    exact_mod_cast hkf
  have hm' : (∑ i ∈ I, (i:ℝ)*f i) = (M:ℝ) := by
    dsimp only [I,f,M,c]
    exact_mod_cast hMf
  have hb : (∑ i ∈ I, |f i-b i|) ≤ L n^4 := by
    refine le_trans (Finset.sum_le_sum ?_) herr
    intro i _
    have ht := abs_sub_abs_le_abs_sub (f i) ((K:ℝ) * distSize c z i)
    have hft : 0 ≤ f i := Nat.cast_nonneg _
    have ht' := abs_sub_abs_le_abs_sub ((K:ℝ) * distSize c z i) (f i)
    rw [abs_of_nonneg hft] at ht ht'
    rw [abs_sub_comm ((K:ℝ) * distSize c z i)] at ht'
    apply abs_le.mpr
    change -|f i - (K:ℝ) * distSize c z i| ≤ f i - |(K:ℝ) * distSize c z i| ∧ _
    exact ⟨by linarith only [ht'],ht⟩
  apply L45_aux26 c b f K |z| (840 * Real.sqrt (L n))
    (by linarith only [hl,hg6,hc]) hk (fun i => abs_nonneg _)
    (fun i => Nat.cast_nonneg _) (L45_aux23 c K z) hf _ (hb.trans h4) _ _
  · simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    change (c:ℝ) * (∑ i ∈ I, f i) - (∑ i ∈ I, (i:ℝ)*f i) ≤ 7*K
    rw [hf,hm']
    linarith only [(le_div_iff₀ hk).mp hm,mul_le_mul_of_nonneg_right hc' hk.le]
  · intro i hi hi'
    have hi'' : 0 < r i := Nat.cast_pos.mp hi'
    have hst : -(10*Real.sqrt (L n)) ≤ (i:ℝ) - M/(K:ℝ) := (abs_le.mp (hsize i hi hi'')).1
    linarith only [hst,hm,hr,hc']
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans hY
theorem L45_aux31 {M K c : ℕ} {P : Fam n} (e : Block n)
    (hr : Rounded n M K c r) (hp : P ∈ shapes e K c r)
    (hsz : ∀ i ∈ Finset.Icc 1 c, 0 < r i →
      2*L n - 20*Real.sqrt (L n) ≤ (i:ℝ) ∧ (i:ℝ) < 3*L n)
    (hex : (∑ i ∈ Finset.Icc 1 c, (r i:ℝ)*Real.exp (40*((c:ℝ)-i))) ≤ Real.exp 6002*K) :
    disj P ∧ P.card = K ∧ unionV P = e ∧
    (∀ U ∈ P, 2*L n - 20*Real.sqrt (L n) ≤ (U.card:ℝ) ∧
      (U.card:ℝ) < 3*L n ∧ (U.card:ℝ) ≤ c ∧
      |(U.card:ℝ) - M/(K:ℝ)| ≤ 10*Real.sqrt (L n)) ∧
    (∑ U ∈ P, Real.exp (40*((c:ℝ)-U.card))) ≤ Real.exp 6002*K := by
  simp only [shapes,bins,Finset.mem_filter,Finset.mem_univ,true_and] at hp
  obtain ⟨⟨hj,hu,hk,hv⟩,he⟩ := hp
  have hi (U : Block n) (h : U ∈ P) : U.card ∈ Finset.Icc 1 c := Finset.mem_Icc.mpr (hv U h)
  refine ⟨hj,hk,hu,?_,?_⟩
  · intro U h
    have hri : 0 < r U.card := by
      rw [← he _ (hi U h)]
      exact Finset.card_pos.mpr ⟨U,Finset.mem_filter.mpr ⟨h,rfl⟩⟩
    obtain ⟨h1,h2⟩ := hsz _ (hi U h) hri
    exact ⟨h1,h2,Nat.cast_le.mpr (hv U h).2,hr.2.2.1 _ (hi U h) hri⟩
  rw [← Finset.sum_fiberwise_of_maps_to hi]
  refine le_trans (Finset.sum_le_sum ?_) hex
  intro i hi
  rw [← he i hi,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro U hu
  rw [(Finset.mem_filter.mp hu).2]
theorem L45_aux32 (ht : typical n A H) {D : Fam n} (hd : D ∈ matchings H j) :
    D ⊆ H ∧ D.card = j ∧ disj D ∧ (leftV D).card = n-A*j := by
  obtain ⟨hd,hj,hp⟩ := Finset.mem_filter.mp hd
  have he := Finset.mem_powerset.mp hd
  have hu : (unionV D).card = A*j := by
    have hh : (D : Set (Block n)).PairwiseDisjoint id := hp
    unfold unionV
    rw [Finset.card_biUnion hh]
    calc
      _ = ∑ _U ∈ D, A := Finset.sum_congr rfl fun U h => (ht.1.2.1 U (he h)).1
      _ = _ := by simp [hj,mul_comm]
  refine ⟨he,hj,hp,?_⟩
  unfold leftV
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hu]
theorem L45_aux33 (ht : typical n A H) {D : Fam n} (hd : D ⊆ H)
    {U : Block n} (hu : U ∈ H) (hu' : U ∉ D) :
    (U ∩ unionV D).card ≤ 1100 := by
  have hs : U ∩ unionV D ⊆ (component H U).biUnion (fun W => (U ∩ W) \ U.filter (fun _ => W = U)) := by
    intro i hi
    obtain ⟨hiu,hid⟩ := Finset.mem_inter.mp hi
    obtain ⟨W,hw,hiw⟩ := Finset.mem_biUnion.mp hid
    have hne : W ≠ U := fun h => hu' (h ▸ hw)
    have huW : ¬ Disjoint U W := fun h => Finset.disjoint_left.mp h hiu hiw
    have hc : W ∈ component H U :=
      Finset.mem_filter.mpr ⟨hd hw,Relation.ReflTransGen.single ⟨hu,hd hw,huW⟩⟩
    exact Finset.mem_biUnion.mpr ⟨W,hc,Finset.mem_sdiff.mpr
      ⟨Finset.mem_inter.mpr ⟨hiu,hiw⟩,fun h => hne (Finset.mem_filter.mp h).2⟩⟩
  refine le_trans (Finset.card_le_card hs) (le_trans (Finset.card_biUnion_le_card_mul _ _ 1 ?_) ?_)
  · intro W hw
    by_cases he : W = U
    · subst W; simp
    exact (Finset.card_le_card Finset.sdiff_subset).trans
      (ht.1.2.2 U hu W (Finset.mem_filter.mp hw).1 (fun h => he h.symm))
  rw [mul_one]
  exact (ht.1.2.1 U hu).2
theorem L45_aux34 (ht : typical n A H) {D F : Fam n}
    (hd : D ∈ matchings H j) (hf : F ∈ matchings H j)
    (T : Block n) (htd : T ⊆ leftV D) (htf : T ⊆ leftV F)
    (hl : L n ≤ (A:ℝ)-1100) :
    (D \ F).card = (F \ D).card ∧
      ((F \ D).card:ℝ) * L n ≤ ((n-A*j:ℕ):ℝ) - T.card := by
  obtain ⟨hsd,hcd,_,hld⟩ := L45_aux32 ht hd
  obtain ⟨hsf,hcf,hjf,_⟩ := L45_aux32 ht hf
  constructor
  · have h1 := Finset.card_sdiff_add_card_inter D F
    have h2 := Finset.card_sdiff_add_card_inter F D
    rw [Finset.inter_comm F] at h2
    omega
  let G := fun U : Block n => U \ unionV D
  have hj : (↑(F \ D) : Set (Block n)).PairwiseDisjoint G :=
    fun _ h _ k ne => (hjf (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp k).1 ne).mono
      Finset.sdiff_subset Finset.sdiff_subset
  have hs : (F \ D).biUnion G ⊆ leftV D \ T := by
    intro i hi
    obtain ⟨U,hu,hiu⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨hiu,hid⟩ := Finset.mem_sdiff.mp hiu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hid⟩,?_⟩
    intro h
    exact (Finset.mem_sdiff.mp (htf h)).2
      (Finset.mem_biUnion.mpr ⟨U,(Finset.mem_sdiff.mp hu).1,hiu⟩)
  have hc := Finset.card_le_card hs
  rw [Finset.card_biUnion hj] at hc
  have he : ((leftV D \ T).card : ℝ) + (T.card:ℝ) = ((n-A*j:ℕ):ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card htd).trans hld
  calc
    _ = ∑ _U ∈ F \ D, L n := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ U ∈ F \ D, ((G U).card : ℝ) := by
      apply Finset.sum_le_sum
      intro U hu
      obtain ⟨huf,hud⟩ := Finset.mem_sdiff.mp hu
      have hh := L45_aux33 ht hsd (hsf huf) hud
      have hc' := Finset.card_sdiff_add_card_inter U (unionV D)
      have hu' := (ht.1.2.1 U (hsf huf)).1
      have he' : (A:ℝ) ≤ (G U).card + (1100:ℝ) := by
        dsimp only [G]
        exact_mod_cast (by omega : A ≤ (U \ unionV D).card + 1100)
      linarith only [hl,he']
    _ ≤ _ := by
      rw [← Nat.cast_sum]
      linarith only [he,(Nat.cast_le.mpr hc : (↑(∑ U ∈ F \ D, (G U).card):ℝ) ≤
        (leftV D \ T).card)]
theorem L45_aux35 (R Q : Fam n) (y : Block n → Block n) (hp : disj R)
    (hy : ∀ U ∈ R, y U ∈ Q) :
    ∃ X : Block n, X ⊆ unionV R ∧
      (∀ U ∈ R, U \ X = U ∩ y U) ∧
      unionV R \ X ⊆ unionV Q ∧
      ((unionV R \ X).card : ℝ) = ∑ U ∈ R, ((U ∩ y U).card : ℝ) := by
  let C := fun U : Block n => U ∩ y U
  let T := R.biUnion C
  have ht : T ⊆ unionV R := by
    intro i h
    obtain ⟨U,hu,hi⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨U,hu,(Finset.mem_inter.mp hi).1⟩
  have he : unionV R \ (unionV R \ T) = T := by
    ext i
    simp only [Finset.mem_sdiff]
    have := @ht i
    tauto
  refine ⟨unionV R \ T,Finset.sdiff_subset,?_,?_,?_⟩
  · intro U hu
    ext i
    constructor
    · intro h
      obtain ⟨hi,hx⟩ := Finset.mem_sdiff.mp h
      have hit : i ∈ T := by
        by_contra hn
        exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨U,hu,hi⟩,hn⟩)
      obtain ⟨W,hw,hiw⟩ := Finset.mem_biUnion.mp hit
      have huw : U = W := by
        by_contra hn
        exact Finset.disjoint_left.mp (hp hu hw hn) hi (Finset.mem_inter.mp hiw).1
      subst W
      exact hiw
    intro h
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp h).1,
      fun hh => (Finset.mem_sdiff.mp hh).2 (Finset.mem_biUnion.mpr ⟨U,hu,h⟩)⟩
  · rw [he]
    intro i hi
    obtain ⟨U,hu,h⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨y U,hy U hu,(Finset.mem_inter.mp h).2⟩
  have hj : (R : Set (Block n)).PairwiseDisjoint C :=
    fun _ h _ k ne => (hp h k ne).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [he,show T.card = ∑ U ∈ R, (C U).card from Finset.card_biUnion hj,Nat.cast_sum]
set_option maxHeartbeats 1200000 in
theorem L45_aux36 (R Q : Fam n) (X : Block n) (y : Block n → Block n) (hq : disj Q)
    (hy : ∀ U ∈ R, y U ∈ Q) (hi : Set.InjOn y (R : Set (Block n)))
    (he : ∀ U ∈ R, U \ X = U ∩ y U) (D : ℝ) :
    let W := unionV Q \ (unionV R \ X)
    let B := Q \ R.image y
    (∀ V ∈ B, V ⊆ W) ∧
    ∃ G ⊆ R ×ˢ W,
      R.image (fun U => (U \ X) ∪ ((G.filter fun p => p.1 = U).image Prod.snd)) ∪ B = Q ∧
      (∑ p ∈ G, (D+100 - Real.log 2 * (p.1 \ X).card)) =
      ∑ U ∈ R, ((y U \ U).card : ℝ) * (D+100 - Real.log 2 * (U \ X).card) := by
  let W := unionV Q \ (unionV R \ X)
  let B := Q \ R.image y
  have hW (V : Block n) (hv : V ∈ Q) (i : Fin n) (hi : i ∈ V)
      (hs : ∀ U ∈ R, y U = V → i ∉ U) : i ∈ W := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨V,hv,hi⟩,?_⟩
    intro h
    obtain ⟨hir,hx⟩ := Finset.mem_sdiff.mp h
    obtain ⟨U,hu,hiu⟩ := Finset.mem_biUnion.mp hir
    have hc : i ∈ U ∩ y U := by rw [← he U hu]; exact Finset.mem_sdiff.mpr ⟨hiu,hx⟩
    by_cases hn : y U = V
    · exact hs U hu hn hiu
    exact Finset.disjoint_left.mp (hq (hy U hu) hv hn) (Finset.mem_inter.mp hc).2 hi
  let F := fun U : Block n => ({U} : Fam n) ×ˢ (y U \ U)
  let G := R.biUnion F
  refine ⟨?_,G,?_,?_,?_⟩
  · intro V hv i hiv
    obtain ⟨hvq,hn⟩ := Finset.mem_sdiff.mp hv
    exact hW V hvq i hiv fun U hu eq => (hn (Finset.mem_image.mpr ⟨U,hu,eq⟩)).elim
  · intro p hp
    obtain ⟨U,hu,hpu⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hpu
    obtain ⟨hyu,hnu⟩ := Finset.mem_sdiff.mp h2
    have hp1 : p.1 = U := Finset.mem_singleton.mp h1
    refine Finset.mem_product.mpr ⟨hp1.symm ▸ hu,hW _ (hy U hu) _ hyu ?_⟩
    intro V hv heq
    have hvu := hi hv hu heq
    exact hvu.symm ▸ hnu
  · have hG (U : Block n) (hu : U ∈ R) :
        (G.filter fun p => p.1 = U).image Prod.snd = y U \ U := by
      ext i
      constructor
      · intro h
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hp,h1⟩ := Finset.mem_filter.mp hp
        obtain ⟨V,_,hv⟩ := Finset.mem_biUnion.mp hp
        have heq : p.1 = V := Finset.mem_singleton.mp (Finset.mem_product.mp hv).1
        rw [← h1,heq]
        exact (Finset.mem_product.mp hv).2
      intro h
      refine Finset.mem_image.mpr ⟨(U,i),Finset.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
      exact Finset.mem_biUnion.mpr ⟨U,hu,Finset.mem_product.mpr ⟨by simp,h⟩⟩
    have hG' (U : Block n) (hu : U ∈ R) :
        (U \ X) ∪ (G.filter fun p => p.1 = U).image Prod.snd = y U := by
      rw [he U hu,hG U hu]
      ext i
      simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
      tauto
    have hi' : R.image (fun U => (U \ X) ∪ (G.filter fun p => p.1 = U).image Prod.snd) =
        R.image y := by
      ext V
      simp only [Finset.mem_image]
      exact ⟨fun ⟨U,hu,h⟩ => ⟨U,hu,(hG' U hu).symm.trans h⟩,
        fun ⟨U,hu,h⟩ => ⟨U,hu,(hG' U hu).trans h⟩⟩
    rw [hi']
    exact Finset.union_sdiff_of_subset (Finset.image_subset_iff.mpr hy)
  have hj : (R : Set (Block n)).PairwiseDisjoint F := by
    intro U hu V hv hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hn ((Finset.mem_singleton.mp (Finset.mem_product.mp hp).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hq).1))
  dsimp only [G]
  rw [Finset.sum_biUnion hj]
  apply Finset.sum_congr rfl
  intro U _
  dsimp only [F]
  rw [Finset.sum_product]
  simp only [Finset.sum_singleton,Finset.sum_const,nsmul_eq_mul]
set_option maxHeartbeats 1000000 in
theorem L45_aux37 (hn : cutoff ≤ n) {D c K : ℝ} (hd : 1000000 ≤ D)
    (hc : g n - 6 ≤ c) (hK : K*L n ≤ n)
    (P B : Fam n)
    (hs : ∀ V ∈ B, L n ≤ (V.card:ℝ) ∧ (V.card:ℝ) ≤ c ∧ (V.card:ℝ) ≤ 3*L n)
    (hm : (∑ V ∈ B, Real.exp (40*(c-V.card))) ≤ Real.exp 6002 * K) :
    (∑ V ∈ B, Real.log 2 * (((pairs V ∩ inside P).card:ℝ) - d V.card)) ≤
      (∑ V ∈ B, (Real.log 2 * ((pairs V ∩ inside P).card:ℝ) -
      (Real.log n - Real.log (L n) - D/8) * V.card - 4*L n)) -
      (100+D/20)*(∑ V ∈ B, (V.card:ℝ)) + Real.exp (Real.log n - D) := by
  have hl : 0 < L n := by linarith only [(L45_aux8 hn).2.1]
  have hcost : L n * Real.exp (-D-6100) * (∑ V ∈ B, Real.exp (40*(c-V.card))) ≤
      Real.exp (Real.log n - D) := by
    refine le_trans (mul_le_mul_of_nonneg_left hm (by positivity)) ?_
    rw [show L n * Real.exp (-D-6100) * (Real.exp 6002 * K) =
        K * L n * (Real.exp (-D-6100) * Real.exp 6002) by ring, ← Real.exp_add]
    refine le_trans (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le) ?_
    nth_rw 1 [← (L45_aux8 hn).2.2.2.1]
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only []
  refine le_trans ?_ (add_le_add le_rfl hcost)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro V hv
  obtain ⟨h1,h2,h3⟩ := hs V hv
  rw [d,Nat.cast_choose_two]
  linarith only [L45_aux21 hn hd hc h1 h2 h3]
theorem L45_aux38 (P R : Fam n) (hp : disj P) (hr : R ⊆ P)
    (y : Block n → Block n) (hi : Set.InjOn y (R:Set (Block n)))
    (X : Block n) (he : ∀ U ∈ R, U \ X = U ∩ y U) (D : ℝ) :
    (∑ V ∈ R.image y, Real.log 2 * (((pairs V ∩ inside P).card:ℝ) - d V.card)) ≤
      (∑ U ∈ R, ((y U \ U).card:ℝ) * (D+100 - Real.log 2 * (U \ X).card)) -
      (D+100) * (∑ U ∈ R, ((y U \ U).card:ℝ)) := by
  rw [Finset.sum_image hi,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro U hu
  rw [he U hu]
  linarith only [L45_aux16 hp U (hr hu) (y U)]
set_option maxHeartbeats 600000 in
theorem L45_aux39 (hn : cutoff ≤ n) {s D d u a b z : ℝ}
    (hd : 1000000 ≤ D) (hd' : 0 ≤ d) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hm : d*L n ≤ s) (hz : u*L n ≤ z) (he : b+z = s)
    (ha : a ≤ b+20*Real.sqrt (L n)*u) :
    -(D+100)*b - (100+D/20)*z ≤
      (d*(-Real.log n) + d*(-Real.log n)) +
      (u*(-Real.log n) + a*(-D)) - 97*s := by
  obtain ⟨_,hl,he',_,hr,_⟩ := L45_aux8 hn
  have h1 : Real.log n ≤ L n := by
    linarith only [he',hl,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (by linarith only [hl] : 0 ≤ L n)]
  have h2 : 400*Real.sqrt (L n) ≤ L n := by
    nlinarith only [hr,Real.sq_sqrt (by linarith only [hl] : 0 ≤ L n), Real.sqrt_nonneg (L n)]
  have h3 : a ≤ b + z/20 := by
    linarith only [ha,hz,mul_le_mul_of_nonneg_right h2 hu]
  linarith only [hm,hz,he,hb,mul_le_mul_of_nonneg_left h3 (by linarith only [hd] : 0 ≤ D),
    mul_le_mul_of_nonneg_left h1 hd',mul_le_mul_of_nonneg_left h1 hu]
set_option maxHeartbeats 1500000 in
theorem L45_aux40 (P Q R : Fam n) (y : Block n → Block n) (X : Block n)
    (M : ℕ) (s m : ℝ)
    (hp : disj P) (hq : disj Q) (hr : R ⊆ P)
    (hy : ∀ U ∈ R, y U ∈ Q) (hi : Set.InjOn y (R:Set (Block n)))
    (he : P.card = Q.card)
    (hP : (unionV P).card = M) (hQ : (unionV Q).card = M)
    (hx : X ⊆ unionV R)
    (ht : ((unionV R \ X).card:ℝ) = ∑ U ∈ R, ((U ∩ y U).card:ℝ))
    (hs : ((unionV R \ X).card:ℝ) + s = M)
    (h1 : ∀ U ∈ P, m - 10*Real.sqrt (L n) ≤ (U.card:ℝ))
    (h2 : ∀ V ∈ Q, L n ≤ (V.card:ℝ) ∧ (V.card:ℝ) ≤ m + 10*Real.sqrt (L n)) :
    let u := ((P \ R).card:ℝ)
    let b := ∑ U ∈ R, ((y U \ U).card:ℝ)
    let z := ∑ V ∈ Q \ R.image y, (V.card:ℝ)
    (X.card:ℝ) ≤ s ∧ b+z = s ∧ u*L n ≤ z ∧ (X.card:ℝ) ≤ b+20*Real.sqrt (L n)*u := by
  let B := Q \ R.image y
  let O := P \ R
  let F := fun U : Block n => (U.card:ℝ)
  let b := ∑ U ∈ R, ((y U \ U).card:ℝ)
  have hsub : R.image y ⊆ Q := Finset.image_subset_iff.mpr hy
  have hR : disj R := fun _ ha _ hb hn => hp (hr ha) (hr hb) hn
  have hsumP : (∑ U ∈ O, F U) + (∑ U ∈ R, F U) = M := by
    rw [show (∑ U ∈ O, F U) + (∑ U ∈ R, F U) = ∑ U ∈ P, F U from Finset.sum_sdiff hr]
    exact (L45_aux13 hp).symm.trans (by rw [hP])
  have hsumQ : (∑ V ∈ B, F V) + (∑ V ∈ R.image y, F V) = M := by
    rw [show (∑ V ∈ B, F V) + (∑ V ∈ R.image y, F V) = ∑ V ∈ Q, F V from Finset.sum_sdiff hsub]
    exact (L45_aux13 hq).symm.trans (by rw [hQ])
  have hxr : ((unionV R \ X).card:ℝ) + X.card = ∑ U ∈ R, F U := by
    refine Eq.trans ?_ (L45_aux13 hR)
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hx
  have hyr : (∑ V ∈ R.image y, F V) = b + ((unionV R \ X).card:ℝ) := by
    rw [Finset.sum_image hi,ht]
    dsimp only [b]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro U _
    rw [Finset.inter_comm U]
    dsimp only [F]
    exact_mod_cast (Finset.card_sdiff_add_card_inter (y U) U).symm
  have hO : B.card = O.card := by
    unfold B O
    rw [Finset.card_sdiff_of_subset hsub,Finset.card_sdiff_of_subset hr,
      Finset.card_image_of_injOn hi,he]
  have hll : (O.card:ℝ)*(m-10*Real.sqrt (L n)) ≤ ∑ U ∈ O, F U := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun U hu => h1 U (Finset.mem_sdiff.mp hu).1
  have huu : (∑ V ∈ B, F V) ≤ (O.card:ℝ)*(m+10*Real.sqrt (L n)) := by
    rw [← hO,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun V hv => (h2 V (Finset.mem_sdiff.mp hv).1).2
  change (X.card:ℝ) ≤ s ∧ b + (∑ V ∈ B, F V) = s ∧
    (O.card:ℝ)*L n ≤ (∑ V ∈ B, F V) ∧ (X.card:ℝ) ≤ b+20*Real.sqrt (L n)*O.card
  refine ⟨?_,?_,?_,?_⟩
  · have ho : 0 ≤ ∑ U ∈ O, F U := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    linarith only [ho,hxr,hsumP,hs]
  · linarith only [hyr,hsumQ,hs]
  · rw [← hO,← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun V hv => (h2 V (Finset.mem_sdiff.mp hv).1).1
  linarith only [hll,huu,hxr,hyr,hsumP,hsumQ]
set_option maxHeartbeats 1800000 in
theorem L45_aux41 (hn : cutoff ≤ n) (P Q R : Fam n)
    (hp : disj P) (hr : R ⊆ P) (y : Block n → Block n)
    (hy : ∀ U ∈ R, y U ∈ Q) (hi : Set.InjOn y (R:Set (Block n)))
    (X : Block n) (he : ∀ U ∈ R, U \ X = U ∩ y U)
    (s D c K p q : ℝ) (hd : 1000000 ≤ D) (hc : g n - 6 ≤ c) (hK : K*L n ≤ n)
    (hs : ∀ V ∈ Q, L n ≤ (V.card:ℝ) ∧ (V.card:ℝ) ≤ c ∧ (V.card:ℝ) ≤ 3*L n)
    (hm : (∑ V ∈ Q, Real.exp (40*(c-V.card))) ≤ Real.exp 6002 * K)
    (hpq : p = q) (hq : 0 ≤ q) (hq' : q*L n ≤ s)
    (hbz : (∑ U ∈ R, ((y U \ U).card:ℝ)) + (∑ V ∈ Q \ R.image y, (V.card:ℝ)) = s)
    (hu : ((P \ R).card:ℝ)*L n ≤ ∑ V ∈ Q \ R.image y, (V.card:ℝ))
    (ha : (X.card:ℝ) ≤ (∑ U ∈ R, ((y U \ U).card:ℝ)) +
      20*Real.sqrt (L n)*(P \ R).card) :
    (∑ V ∈ Q, Real.log 2 * (((pairs V ∩ inside P).card:ℝ) - d V.card)) ≤
      ((p*(-Real.log n) + q*(-Real.log n)) +
      (((P \ R).card:ℝ)*(-Real.log n) + X.card*(-D))) +
      ((∑ U ∈ R, ((y U \ U).card:ℝ)*(D+100 - Real.log 2 * (U \ X).card)) +
       (∑ V ∈ Q \ R.image y, (Real.log 2 * ((pairs V ∩ inside P).card:ℝ) -
        (Real.log n - Real.log (L n) - D/8) * V.card - 4*L n))) +
      (Real.exp (Real.log n - D) - 97*s) := by
  have hsub : R.image y ⊆ Q := Finset.image_subset_iff.mpr hy
  have hmb : (∑ V ∈ Q \ R.image y, Real.exp (40*(c-V.card))) ≤ Real.exp 6002 * K :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun _ _ _ => (Real.exp_pos _).le)).trans hm
  have hB := L45_aux37 hn hd hc hK P (Q \ R.image y)
    (fun V hv => hs V (Finset.mem_sdiff.mp hv).1) hmb
  have hR := L45_aux38 P R hp hr y hi X he D
  have hS := L45_aux39 hn hd hq (Nat.cast_nonneg _) (Finset.sum_nonneg
    (fun _ _ => Nat.cast_nonneg _)) hq' hu hbz ha
  have hA := Finset.sum_sdiff
    (f := fun V => Real.log 2 * (((pairs V ∩ inside P).card:ℝ) - d V.card)) hsub
  subst p
  linarith only [hA,hB,hR,hS]
theorem L45_aux42 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) (i : Item n) (hi : i ∈ (sparseTrial A k H j r).C) :
    i.1 ∈ matchings H j ∧ admissS H i.2 ∧
    disj i.2 ∧ i.2.card = k-j ∧ unionV i.2 = leftV i.1 ∧
    (∀ U ∈ i.2, 2*L n - 20*Real.sqrt (L n) ≤ (U.card:ℝ) ∧
      (U.card:ℝ) < 3*L n ∧ (U.card:ℝ) ≤ ((A-1:ℕ):ℝ) ∧
      |(U.card:ℝ) - (↑(n-A*j:ℕ):ℝ)/(↑(k-j:ℕ):ℝ)| ≤ 10*Real.sqrt (L n)) ∧
    (∑ U ∈ i.2, Real.exp (40*((↑(A-1:ℕ):ℝ)-U.card))) ≤ Real.exp 6002*(↑(k-j:ℕ):ℝ) := by
  change i ∈ tokens (matchings H j) (k-j) (A-1) r (admissS H) at hi
  simp only [tokens, Finset.mem_filter,Finset.mem_univ,true_and] at hi
  obtain ⟨hm,hs,ha⟩ := hi
  obtain ⟨_,hsz,hex⟩ := L45_aux30 hn h u
  exact ⟨hm,ha,L45_aux31 _ u.profile.1 hs hsz hex⟩
theorem L45_aux43 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r)
    (i l : Item n) (hi : i ∈ (sparseTrial A k H j r).C)
    (hj : l ∈ (sparseTrial A k H j r).C) :
    ∃ s ∈ Finset.range (n+1), cores i.2 l.2 + s = ((n-A*j:ℕ):ℝ) := by
  obtain ⟨hd,_,hp,_,hP,hsize,_⟩ := L45_aux42 hn h u i hi
  obtain ⟨_,_,hq,_,_,hsize',_⟩ := L45_aux42 hn h u l hj
  obtain ⟨R,hr,y,_,hy,_,hcore⟩ := L45_aux12 i.2 l.2 hp hq
    (fun U hu => (hsize U hu).2.1) (fun V hv => (hsize' V hv).2.1)
  have hR : disj R := fun _ ha _ hb hne => hp (hr ha) (hr hb) hne
  obtain ⟨X,_,_,_,he⟩ := L45_aux35 R l.2 y hR (fun U hu => (hy U hu).1)
  let T := unionV R \ X
  have hs : T ⊆ unionV i.2 := by
    intro v hv
    obtain ⟨U,hu,hh⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hv).1
    exact Finset.mem_biUnion.mpr ⟨U,hr hu,hh⟩
  have ht := Finset.card_le_card hs
  rw [hP,(L45_aux32 u.ht hd).2.2.2] at ht
  refine ⟨n-A*j-T.card,Finset.mem_range.mpr (by omega),?_⟩
  rw [hcore,← he]
  change (T.card:ℝ) + _ = _
  exact_mod_cast (by omega : T.card + (n-A*j-T.card) = n-A*j)
set_option maxHeartbeats 3000000 in
theorem L45_aux44 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r)
    {J F P Q : Fam n} (hi : (J,P) ∈ (sparseTrial A k H j r).C)
    (hj : (F,Q) ∈ (sparseTrial A k H j r).C)
    (s D : ℝ) (hd : 1000000 ≤ D)
    (hs : cores P Q + s = ((n-A*j:ℕ):ℝ)) :
    ∃ R ⊆ P, ∃ X : Block n,
      let W := leftV F \ (unionV R \ X)
      (W.card:ℝ) = s ∧ (X.card:ℝ) ≤ s ∧
      (∀ U ∈ R, 3*L n ≤ 2*((U \ X).card:ℝ)) ∧
      ∃ G ⊆ R ×ˢ W, ∃ B : Fam n,
        (∀ V ∈ B, V ⊆ W ∧ ∀ U ∈ P, 2*((U ∩ V).card:ℝ) < 3*L n) ∧
        R.image (fun U => (U \ X) ∪ ((G.filter fun p => p.1 = U).image Prod.snd)) ∪ B = Q ∧
        (∑ V ∈ Q, Real.log 2 * (((pairs V ∩ inside P).card:ℝ) - d V.card)) ≤
          ((((J \ F).card:ℝ)*(-Real.log n) + (F \ J).card*(-Real.log n)) +
          (((P \ R).card:ℝ)*(-Real.log n) + X.card*(-D))) +
          ((∑ p ∈ G, (D+100 - Real.log 2 * (p.1 \ X).card)) +
           (∑ V ∈ B, (Real.log 2 * ((pairs V ∩ inside P).card:ℝ) -
            (Real.log n - Real.log (L n) - D/8) * V.card - 4*L n))) +
          (Real.exp (Real.log n - D) - 97*s) := by
  obtain ⟨hJ,_,hp,hpK,hP,hps,_⟩ := L45_aux42 hn h u (J,P) hi
  obtain ⟨hF,_,hq,hqK,hQ,hqs,hqm⟩ := L45_aux42 hn h u (F,Q) hj
  change unionV P = leftV J at hP
  change unionV Q = leftV F at hQ
  have hsz := (L45_aux27 hn).2.2.1
  have hj0 : j ≤ H.card := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp u.hj).1
    omega
  obtain ⟨_,_,hc,_,ha⟩ := L45_aux28 hn h ((Nat.cast_le.mpr hj0).trans u.ht.1.1)
  have hKl := (L45_aux30 hn h u).1
  obtain ⟨R,hr,y,hiy,hy,hnc,hcore⟩ := L45_aux12 P Q hp hq
    (fun U hu => (hps U hu).2.1) (fun V hv => (hqs V hv).2.1)
  have hR : disj R := fun _ ha _ hb hne => hp (hr ha) (hr hb) hne
  have hym (U : Block n) (hu : U ∈ R) := (hy U hu).1
  obtain ⟨X,hx,he,htq,ht⟩ := L45_aux35 R Q y hR hym
  have ht' : ((unionV R \ X).card:ℝ) + s = ((n-A*j:ℕ):ℝ) := by rw [ht,← hcore,hs]
  have htJ : unionV R \ X ⊆ leftV J := by
    rw [← hP]
    intro v hv
    obtain ⟨U,hu,hh⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hv).1
    exact Finset.mem_biUnion.mpr ⟨U,hr hu,hh⟩
  have htF : unionV R \ X ⊆ leftV F := hQ ▸ htq
  have hlJ := (L45_aux32 u.ht hJ).2.2.2
  have hlF := (L45_aux32 u.ht hF).2.2.2
  have hW : ((leftV F \ (unionV R \ X)).card:ℝ) = s := by
    have hW' : ((leftV F \ (unionV R \ X)).card:ℝ) +
        (unionV R \ X).card = ((n-A*j:ℕ):ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card htF).trans hlF
    linarith only [hW',ht']
  obtain ⟨heq,hpays⟩ := L45_aux34 u.ht hJ hF _ htJ htF ha
  have hpays' : ((F \ J).card:ℝ)*L n ≤ s := by linarith only [hpays,ht']
  obtain ⟨hX,hbz,hu,hAB⟩ := L45_aux40 P Q R y X (n-A*j) s
    ((↑(n-A*j:ℕ):ℝ)/(↑(k-j:ℕ):ℝ)) hp hq hr hym hiy (hpK.trans hqK.symm)
    (by rw [hP,hlJ]) (by rw [hQ,hlF]) hx ht ht'
    (fun U hu => by linarith only [(abs_le.mp (hps U hu).2.2.2).1])
    (fun V hv => ⟨hsz.trans (hqs V hv).1,
      by linarith only [(abs_le.mp (hqs V hv).2.2.2).2]⟩)
  have hg := L45_aux36 R Q X y hq hym hiy he D
  dsimp only at hg
  rw [hQ] at hg
  obtain ⟨hB,G,hG,hdec,hw⟩ := hg
  refine ⟨R,hr,X,hW,hX,?_,G,hG,Q \ R.image y,?_,hdec,?_⟩
  · intro U hu
    rw [he U hu]
    exact (hy U hu).2
  · exact fun V hv => ⟨hB V hv,hnc V hv⟩
  rw [hw]
  exact L45_aux41 hn P Q R hp hr y hym hiy X he s D _ _ _ _ hd hc hKl
    (fun V hv => ⟨hsz.trans (hqs V hv).1,(hqs V hv).2.2.1,(hqs V hv).2.1.le⟩)
    hqm (by exact_mod_cast heq) (Nat.cast_nonneg _) hpays' hbz hu hAB
theorem L45_aux45 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r) {P : Fam n} (hp : P.card = k-j) :
    H.card ≤ n ∧ P.card ≤ n := by
  have hl : 1 ≤ L n := by linarith only [(L45_aux8 hn).2.1]
  have hh := (L45_aux28 hn h u.ht.1.1).1
  have hP := (L45_aux30 hn h u).1
  have h1 : 1 ≤ 1000*L n^2 := by nlinarith only [hl]
  have h2 : (H.card:ℝ) ≤ n := by
    linarith only [hh,h1,mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) H.card)]
  rw [hp]
  refine ⟨Nat.cast_le.mp h2,(Nat.cast_le (α := ℝ)).mp ?_⟩
  linarith only [hP,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (k-j))]
theorem L45_aux46 (hn : cutoff ≤ n) (H P : Fam n) (hH : H.card ≤ n) (hP : P.card ≤ n)
    (D : ℝ) :
    (∑ t ∈ (H.powerset ×ˢ H.powerset) ×ˢ
      (P.powerset ×ˢ (Finset.univ : Block n).powerset),
      Real.exp ((t.1.1.card*(-Real.log n) + t.1.2.card*(-Real.log n)) +
        (t.2.1.card*(-Real.log n) + t.2.2.card*(-D)))) ≤
      Real.exp ((1+1)+(1+Real.exp (Real.log n-D))) := by
  have h1 := (L45_aux8 hn).2.2.2.1
  have hpool (Y : Fam n) (hy : Y.card ≤ n) :
      (∑ Z ∈ Y.powerset, Real.exp (Z.card * (-Real.log n))) ≤ Real.exp 1 := by
    refine (L45_aux2 Y _).trans (Real.exp_le_exp.mpr ?_)
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy) (Real.exp_pos _).le) ?_
    nth_rw 1 [← h1]
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hall :
      (∑ Z ∈ (Finset.univ : Block n).powerset, Real.exp (Z.card * (-D))) ≤
        Real.exp (Real.exp (Real.log n-D)) := by
    refine (L45_aux2 _ _).trans (Real.exp_le_exp.mpr ?_)
    rw [Finset.card_univ,Fintype.card_fin,sub_eq_add_neg,Real.exp_add,h1]
  exact L45_aux17 _ _ _ _ _ _
    (L45_aux17 _ _ _ _ _ _ (hpool H hH) (hpool H hH))
    (L45_aux17 _ _ _ _ _ _ (hpool P hP) hall)
set_option maxHeartbeats 800000 in
theorem L45_aux47 (hn : cutoff ≤ n)
    (P R : Fam n) (X W : Block n) (s D : ℝ) (hd : 1000000 ≤ D)
    (hu : D ≤ 0.95*Real.log n) (hs : s ≤ Real.exp (Real.log n-D))
    (hp : disj P) (hp' : P.card ≤ n) (hr : R ⊆ P)
    (hsize : ∀ U ∈ P, 2*L n - 20*Real.sqrt (L n) ≤ (U.card:ℝ) ∧
      (U.card:ℝ) < 3*L n)
    (hw : (W.card:ℝ) = s) (hx : (X.card:ℝ) ≤ s)
    (hcore : ∀ U ∈ R, 3*L n ≤ 2*((U \ X).card:ℝ)) :
    (∑ p ∈ (R ×ˢ W).powerset ×ˢ
      (W.powerset.filter (fun V => ∀ U ∈ P, 2*((U ∩ V).card:ℝ) < 3*L n)).powerset,
      Real.exp ((∑ e ∈ p.1, (D+100 - Real.log 2 * (e.1 \ X).card)) +
      ∑ V ∈ p.2, (Real.log 2 * ((pairs V ∩ inside P).card:ℝ) -
        (Real.log n - Real.log (L n) - D/8)*V.card - 4*L n))) ≤ Real.exp (s+1) := by
  have hj : disj R := fun _ h _ h' ne => hp (hr h) (hr h') ne
  have hG := L45_aux20 hn hd hu hs R W X hj ((Finset.card_le_card hr).trans hp')
    hw hx (fun U h => (hsize U (hr h)).1) hcore
  let B := W.powerset.filter fun V => ∀ U ∈ P, 2*((U ∩ V).card:ℝ) < 3*L n
  let t := Real.log n - Real.log (L n) - D/8
  let f := fun V : Block n => Real.log 2 * ((pairs V ∩ inside P).card:ℝ) - t*V.card - 4*L n
  have hB : (∑ Y ∈ B.powerset, Real.exp (∑ V ∈ Y, f V)) ≤ Real.exp 1 := by
    refine (L45_aux1 B f).trans (Real.exp_le_exp.mpr ?_)
    obtain ⟨ht,hW,_⟩ := L45_aux10 hn hd hu hs
    apply L45_aux7 hp (fun U h => (hsize U h).2.le) W t
      (by linarith only [(L45_aux8 hn).2.1]) ht (by rw [hw]; exact hW)
    intro V hv
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hv
    exact ⟨Finset.mem_powerset.mp ha,hb⟩
  exact L45_aux17 _ _ _ _ _ _ hG hB
set_option maxHeartbeats 4000000 in
theorem L45_aux48 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r)
    {J P : Fam n} (hi : (J,P) ∈ (sparseTrial A k H j r).C)
    (s D : ℝ) (hd : 1000000 ≤ D) (hu : D ≤ 0.95*Real.log n)
    (hs : s ≤ Real.exp (Real.log n-D))
    (E : Finset (Item n)) (hE : ∀ l ∈ E, l ∈ (sparseTrial A k H j r).C ∧
      cores P l.2 + s = ((n-A*j:ℕ):ℝ)) :
    (∑ l ∈ E, agreeCost H P l.2) ≤
      Real.exp (((1+1)+(1+Real.exp (Real.log n-D))) +
        ((s+1)+(Real.exp (Real.log n-D)-97*s))) := by
  obtain ⟨hJ,_,hp,hpK,hP,hps,_⟩ := L45_aux42 hn h u (J,P) hi
  obtain ⟨hh,hpk⟩ := L45_aux45 hn h u (P := P) hpK
  let A₁ := (Fam n × Fam n) × (Fam n × Block n)
  let A₂ := Finset (Block n × Fin n) × Fam n
  let T : Finset A₁ := (H.powerset ×ˢ H.powerset) ×ˢ
    (P.powerset ×ˢ (Finset.univ : Block n).powerset)
  let F := fun t : A₁ => (J \ t.1.1) ∪ t.1.2
  let R := fun t : A₁ => P \ t.2.1
  let X := fun t : A₁ => t.2.2
  let W := fun t : A₁ => leftV (F t) \ (unionV (R t) \ X t)
  let w := fun t : A₁ =>
    ((t.1.1.card:ℝ)*(-Real.log n) + t.1.2.card*(-Real.log n)) +
    (t.2.1.card*(-Real.log n) + t.2.2.card*(-D))
  let ok := fun t : A₁ => ((W t).card:ℝ) = s ∧ ((X t).card:ℝ) ≤ s ∧
    ∀ U ∈ R t, 3*L n ≤ 2*((U \ X t).card:ℝ)
  let Y := fun t : A₁ => (R t ×ˢ W t).powerset ×ˢ
    ((W t).powerset.filter (fun V => ∀ U ∈ P, 2*((U ∩ V).card:ℝ) < 3*L n)).powerset
  let v := fun (t : A₁) (p : A₂) =>
    (∑ e ∈ p.1, (D+100 - Real.log 2 * (e.1 \ X t).card)) +
    (∑ V ∈ p.2, (Real.log 2 * ((pairs V ∩ inside P).card:ℝ) -
      (Real.log n - Real.log (L n) - D/8)*V.card - 4*L n))
  let dec := fun (t : A₁) (p : A₂) =>
    (F t, (R t).image (fun U => (U \ X t) ∪
      ((p.1.filter fun e => e.1 = U).image Prod.snd)) ∪ p.2)
  let f := fun l : Item n =>
    ∑ V ∈ l.2, Real.log 2 * (((pairs V ∩ inside P).card:ℝ) - d V.card)
  have hfe : (∑ l ∈ E, agreeCost H P l.2) = ∑ l ∈ E, Real.exp (f l) := by
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨_,ha,hq,_⟩ := L45_aux42 hn h u l (hE l hl).1
    exact L45_aux15 P l.2 hq ha
  rw [hfe]
  apply L45_aux18 E f T w ok Y v dec _ _ _ (L45_aux46 hn H P hh hpk D)
  · intro t _ ht
    exact L45_aux47 hn P (R t) (X t) (W t) s D hd hu hs hp hpk
      Finset.sdiff_subset (fun U hu => ⟨(hps U hu).1,(hps U hu).2.1⟩)
      ht.1 ht.2.1 ht.2.2
  intro l hl
  obtain ⟨J',Q⟩ := l
  obtain ⟨hj,he⟩ := hE _ hl
  obtain ⟨S,hS,Z,hW,hZ,hc,G,hG,B,hB,hdec,hcost⟩ :=
    L45_aux44 hn h u hi hj s D hd he
  let t : A₁ := ((J \ J',J' \ J),(P \ S,Z))
  have hJ' : J' ∈ matchings H j := (L45_aux42 hn h u _ hj).1
  have hJ0 : J ⊆ H := (L45_aux32 u.ht hJ).1
  have hJ1 : J' ⊆ H := (L45_aux32 u.ht hJ').1
  have ht : t ∈ T := Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
       (fun _ h => hJ0 (Finset.mem_sdiff.mp h).1),
      Finset.mem_powerset.mpr (fun _ h => hJ1 (Finset.mem_sdiff.mp h).1)⟩,
     Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
       Finset.mem_powerset.mpr (Finset.subset_univ _)⟩⟩
  have hFt : F t = J' := by
    change (J \ (J \ J')) ∪ (J' \ J) = J'
    ext U
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hRt : R t = S := by
    change P \ (P \ S) = S
    ext U
    simp only [Finset.mem_sdiff]
    have := @hS U
    tauto
  have hXt : X t = Z := rfl
  have hWt : W t = leftV J' \ (unionV S \ Z) := by
    dsimp only [W]
    rw [hFt,hRt,hXt]
  refine ⟨t,ht,?_,(G,B),?_,?_,?_⟩
  · dsimp only [ok]
    rw [hWt,hXt,hRt]
    exact ⟨hW,hZ,hc⟩
  · dsimp only [Y]
    rw [hWt,hRt]
    refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hG,Finset.mem_powerset.mpr ?_⟩
    intro V hv
    simp only [Finset.mem_filter,Finset.mem_powerset]
    exact hB V hv
  · dsimp only [dec]
    rw [hFt,hRt,hXt,hdec]
  exact hcost
set_option maxHeartbeats 600000 in
theorem L45_aux49 (hn : cutoff ≤ n) :
    ((n:ℝ)+1) * Real.exp (4+2*Real.exp (Real.log n/20)) ≤
      Real.exp (powN n (1/10)) := by
  obtain ⟨np,hl,he,hexp,_⟩ := L45_aux8 hn
  have hN : 10^15 ≤ Real.log n := by
    linarith only [he,hl,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (by linarith only [hl] : 0 ≤ L n)]
  have h1 : (n:ℝ)+1 ≤ Real.exp (Real.log n+1) := by
    have hn' : 1 ≤ (n:ℝ) := by linarith only [hexp,Real.add_one_le_exp (Real.log n),hN]
    rw [Real.exp_add,hexp]
    linarith only [hn',mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) np.le]
  have h2 : Real.log n+5 ≤ Real.exp (Real.log n/20) := by
    rw [show Real.log n/20 = Real.log n/40 + Real.log n/40 by ring,Real.exp_add]
    nlinarith only [hN, Real.add_one_le_exp (Real.log n/40)]
  refine le_trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_le_exp,powN,Real.rpow_def_of_pos np,
    show Real.log n * (1/10) = Real.log n/20 + Real.log n/20 by ring,Real.exp_add]
  nlinarith only [h2,hN]
set_option maxHeartbeats 800000 in
theorem L45_aux50 (hn : cutoff ≤ n) (h : Sparse n A x)
    (u : ThinSetup n A k H j r)
    {J P : Fam n} (hi : (J,P) ∈ (sparseTrial A k H j r).C) (s : ℕ)
    (E : Finset (Item n)) (hE : ∀ l ∈ E, l ∈ (sparseTrial A k H j r).C ∧
      (1-Real.exp (-1000000)) * ((n-A*j:ℕ):ℝ) < cores P l.2 ∧
      cores P l.2 + s = ((n-A*j:ℕ):ℝ)) :
    (∑ l ∈ E, agreeCost H P l.2) ≤ Real.exp (4+2*Real.exp (Real.log n/20)) := by
  by_cases he : E.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]
    exact (Real.exp_pos _).le
  obtain ⟨l,hl⟩ := he
  obtain ⟨_,hne,hco⟩ := hE l hl
  have hs : (s:ℝ) ≤ Real.exp (-1000000) * n := by
    have hm : ((n-A*j:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
    linarith only [hne,hco,mul_le_mul_of_nonneg_left hm (Real.exp_pos (-1000000)).le]
  obtain ⟨D,hd,hu,hs',hmax⟩ := L45_aux9 hn hs
  refine (L45_aux48 hn h u hi s D hd hu hs' E
    (fun l hl => ⟨(hE l hl).1,(hE l hl).2.2⟩)).trans (Real.exp_le_exp.mpr ?_)
  have hb : max (s:ℝ) (Real.exp (Real.log n/20)) ≤ s + Real.exp (Real.log n/20) :=
    max_le (by linarith only [Real.exp_pos (Real.log n/20)])
      (by linarith only [Nat.cast_nonneg (α := ℝ) s])
  linarith only [hmax,hb,Nat.cast_nonneg (α := ℝ) s]
theorem L45 (hn : cutoff ≤ n) (h : Sparse n A x) (cat : Catalog n)
    (u : ThinSetup n A k H j r) : (sparseTrial A k H j r).CloseSum := by
  clear cat
  intro i hi
  obtain ⟨J,P⟩ := i
  let T := sparseTrial A k H j r
  let E := T.C.filter (fun l => T.near (J,P) l)
  let M := n-A*j
  let B := fun s : ℕ => E.filter fun l => cores P l.2 + s = (M:ℝ)
  let f := fun l : Item n => agreeCost H P l.2
  change (∑ l ∈ E, f l) ≤ Real.exp (powN n (1/10))
  have htotal : (∑ s ∈ Finset.range (n+1), ∑ l ∈ B s, f l) = ∑ l ∈ E, f l := by
    dsimp only [B]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨s,hs,he⟩ := L45_aux43 hn h u (J,P) l hi (Finset.mem_filter.mp hl).1
    change cores P l.2 + s = (M:ℝ) at he
    rw [Finset.sum_eq_single_of_mem s hs,if_pos he]
    intro z _ hne
    apply if_neg
    intro he'
    have hh : (z:ℝ) = s := by linarith only [he,he']
    exact hne (Nat.cast_inj.mp hh)
  rw [← htotal]
  refine le_trans ?_ (L45_aux49 hn)
  calc
    _ ≤ ∑ _s ∈ Finset.range (n+1), Real.exp (4+2*Real.exp (Real.log n/20)) := by
      apply Finset.sum_le_sum
      intro s _
      apply L45_aux50 hn h u hi s (B s)
      intro l hl
      obtain ⟨hle,he⟩ := Finset.mem_filter.mp hl
      obtain ⟨hc,hne⟩ := Finset.mem_filter.mp hle
      exact ⟨hc,hne,he⟩
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one]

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
theorem sparseStep : OMA.R_erdos_1156_R3_H2_R1.H3 := by
  intro n A x hn logN center ha hx lo hi
  have h : Sparse n A x := ⟨ha, hx, lo, hi⟩
  intro budget δ k H z hz
  obtain ⟨cat, law, j, r, ⟨hk, ht, he, hj, high, best, unused, profile⟩, hrec⟩ :=
    trialMember n A k H z hz
  have u : ThinSetup n A k H j r := ⟨hk, ht, he, hj, high, best, unused, profile⟩
  subst z
  exact ⟨L44 hn h cat u, L45 hn h cat u⟩

end
end OMA.S_erdos_1156
theorem OMA.solution : OMA.R_erdos_1156_R3_H2_R1.H3 := OMA.S_erdos_1156.sparseStep
