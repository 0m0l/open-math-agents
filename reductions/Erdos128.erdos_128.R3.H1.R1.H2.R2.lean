import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1

/-
Reduction Erdos128.erdos_128.R3.H1.R1.H2.R2 of step Erdos128.erdos_128.R3.H1.R1.H2
Credit: @damred.
The cyclic integral pivot construction is adapted from the merged parent by Need17Bread.
We prove a deletion-versus-variance stability estimate for arbitrary finite graphs of even order.
Given a cyclic five-colouring with at most b exceptional edges and densities of its five
nonconsecutive pairs of sizes sᵢ, a nonsparse graph with b ≤ n²/50 must have every sᵢ < n/2
and 25 Σ sᵢ² < 20 n² + 250 b. Equivalently, Σ(5sᵢ−2n)² < 250 b.
Unlike mere pentagon homomorphism, exceptional edges may be concentrated anywhere.
At b ≤ n²/40000 this reduces the remaining near-pentagon difficulty to genuinely balanced
weight profiles, and leaves a separate residual quantitatively far from all five-role assignments.
H1 asks for the near case without the parent's many density, colouring and matching hypotheses.
This is quantitative partial progress, not the unrestricted conjecture.
-/

namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2
open Finset
private lemma edges_edit {V : Type} [Fintype V] [DecidableEq V]
 (G : SimpleGraph V) (S A B : Finset V) (F : Finset (Sym2 V))
 (cover : ∀u∈S,∀v∈S,G.Adj u v → s(u,v) ∈ F ∨ (u∈A ∧ v∈B) ∨ (u∈B ∧ v∈A)) :
 (G.induce (S:Set V)).edgeSet.ncard ≤ A.card*B.card+F.card := by
 classical
 let g : V × V → Sym2 V := fun p=>s(p.1,p.2)
 let Q := (A ×ˢ B).image g
 have inj : Function.Injective (Sym2.map (Subtype.val : {x // x ∈ (S : Set V)} → V)) :=
  Sym2.map.injective Subtype.val_injective
 rw [← Set.ncard_image_of_injective _ inj]
 have sub : Sym2.map (Subtype.val : {x // x ∈ (S:Set V)} → V) '' (G.induce (S:Set V)).edgeSet ⊆
  ((F ∪ Q : Finset (Sym2 V)) : Set (Sym2 V)) := by
  rintro _ ⟨uv,h,rfl⟩
  induction uv using Sym2.ind with
  | _ u v =>
   have adj : G.Adj u.1 v.1 := h
   apply Finset.mem_coe.mpr
   apply Finset.mem_union.mpr
   rcases cover u.1 u.2 v.1 v.2 adj with bad | ab | ba
   · exact Or.inl bad
   · exact Or.inr (Finset.mem_image.mpr ⟨(u.1,v.1),Finset.mem_product.mpr ab,rfl⟩)
   · exact Or.inr (Finset.mem_image.mpr ⟨(v.1,u.1),Finset.mem_product.mpr ⟨ba.2,ba.1⟩,by simp [g,Sym2.eq_swap]⟩)
 calc
  _ ≤ ((F ∪ Q : Finset (Sym2 V)) : Set (Sym2 V)).ncard := Set.ncard_le_ncard sub (Set.toFinite _)
  _ = (F ∪ Q).card := Set.ncard_coe_finset _
  _ ≤ F.card + Q.card := Finset.card_union_le _ _
  _ ≤ F.card+(A×ˢ B).card := Nat.add_le_add_left Finset.card_image_le _
  _ = _ := by rw[Finset.card_product];omega

private lemma fin5_not_adj_step2 :
    ∀ i a b : Fin 5, (a = i ∨ a = i + 2) → (b = i ∨ b = i + 2) →
      (a + 1 = b ∨ b + 1 = a) → False := by
  decide

private lemma fin5_adj_triple_right :
    ∀ i a b : Fin 5,
      (a = i ∨ a = i + 2 ∨ a = i + 3) →
      (b = i ∨ b = i + 2 ∨ b = i + 3) →
      (a + 1 = b ∨ b + 1 = a) →
      (a = i + 2 ∧ b = i + 3) ∨ (a = i + 3 ∧ b = i + 2) := by
  decide

private lemma fin5_adj_triple_left :
    ∀ i a b : Fin 5,
      (a = i ∨ a = i + 2 ∨ a = i + 4) →
      (b = i ∨ b = i + 2 ∨ b = i + 4) →
      (a + 1 = b ∨ b + 1 = a) →
      (a = i ∧ b = i + 4) ∨ (a = i + 4 ∧ b = i) := by
  decide

private lemma spread_five (m s0 s1 s2 s3 s4 b : ℕ)
    (hsum : s0 + s1 + s2 + s3 + s4 = 4 * m)
    (h0 : s0 ≤ m) (h1 : s1 ≤ m) (h2 : s2 ≤ m) (h3 : s3 ≤ m) (h4 : s4 ≤ m)
    (spread : 20 * (2*m)^2 + 250*b ≤ 25*(s0^2+s1^2+s2^2+s3^2+s4^2)) :
    25 * s0 * (m - s0) + 50*b ≤ 4 * m ^ 2 ∨
    25 * s1 * (m - s1) + 50*b ≤ 4 * m ^ 2 ∨
    25 * s2 * (m - s2) + 50*b ≤ 4 * m ^ 2 ∨
    25 * s3 * (m - s3) + 50*b ≤ 4 * m ^ 2 ∨
    25 * s4 * (m - s4) + 50*b ≤ 4 * m ^ 2 := by
  by_contra h
  push Not at h
  rcases h with ⟨g0, g1, g2, g3, g4⟩
  zify [h0,h1,h2,h3,h4] at hsum spread g0 g1 g2 g3 g4
  have sm := congrArg (fun z : ℤ => 25 * (m:ℤ) * z) hsum
  change 25*(m:ℤ)*((s0:ℤ)+(s1:ℤ)+(s2:ℤ)+(s3:ℤ)+(s4:ℤ))=25*(m:ℤ)*(4*(m:ℤ)) at sm
  nlinarith only[sm,spread,g0,g1,g2,g3,g4]

/-- Quantitative unequal-colour, arbitrary-error extension of the pentagon pivot bound;
no triangle-free or proper-colouring hypothesis is used in this lemma. -/
theorem c5_spread {V : Type} [Fintype V] (G : SimpleGraph V) (heven : 2 ∣ Fintype.card V)
 (φ:V→Fin 5) (F:Finset (Sym2 V)) (hφ:(∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u))
 (hbudget:50*F.card≤Fintype.card V^2)
 (hspread:let s:=(fun i : Fin 5 => ((Finset.univ : Finset V).filter fun v => φ v = i).card + ((Finset.univ : Finset V).filter fun v => φ v = i+2).card); (∀i : Fin 5, 2*s i < Fintype.card V) →20*(Fintype.card V)^2+250*F.card ≤ 25*(∑i,s i^2)) :
  ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨m, hm⟩ := heven
  let P : Fin 5 → Finset V := fun i => Finset.univ.filter (fun v => φ v = i)
  let x : Fin 5 → ℕ := fun i => (P i).card
  let s : Fin 5 → ℕ := fun i => x i + x (i + 2)
  have hmemP : ∀ (i : Fin 5) (v : V), v ∈ P i ↔ φ v = i := by
    intro i v
    simp [P]
  have hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rw [hmemP] at hvi hvj
    exact hij (hvi.symm.trans hvj)
  have hsum_x : x 0 + x 1 + x 2 + x 3 + x 4 = 2 * m := by
    have hpart : (Finset.univ : Finset (Fin 5)).biUnion P = Finset.univ := by
      ext v; simp [P]
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij), Finset.card_univ, hm] at hcard
    rw [Fin.sum_univ_five] at hcard
    exact hcard
  by_cases hbig : ∃ i : Fin 5, m ≤ s i
  · obtain ⟨i, hi⟩ := hbig
    have hne02 : i ≠ i + 2 := by fin_cases i <;> decide
    let S : Finset V := P i ∪ P (i + 2)
    have hScard : S.card = s i := by
      simp only [S, s, x, Finset.card_union_of_disjoint (hdisj i (i + 2) hne02)]
    have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ F.card := by
      have h0 := edges_edit G S ∅ ∅ F (by
        intro u hu v hv hadj
        rcases hφ u v hadj with dead | good
        · exact Or.inl dead
        apply Or.inr
        have hφu : φ u = i ∨ φ u = i + 2 := by
          simpa only [S, Finset.mem_union, hmemP] using hu
        have hφv : φ v = i ∨ φ v = i + 2 := by
          simpa only [S, Finset.mem_union, hmemP] using hv
        exact False.elim (fin5_not_adj_step2 i (φ u) (φ v) hφu hφv good))
      simpa using h0
    refine ⟨(S : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hScard, hm]
      omega
    · exact (Nat.mul_le_mul_left 50 hedg).trans hbudget
  · push Not at hbig
    have hs0 : s 0 = x 0 + x 2 := rfl
    have hs1 : s 1 = x 1 + x 3 := rfl
    have hs2 : s 2 = x 2 + x 4 := rfl
    have hs3 : s 3 = x 3 + x 0 := rfl
    have hs4 : s 4 = x 4 + x 1 := rfl
    have hsum_s : s 0 + s 1 + s 2 + s 3 + s 4 = 4 * m := by omega
    have hsum_rot : ∀ j : Fin 5,
        x j + x (j + 1) + x (j + 2) + x (j + 3) + x (j + 4) = 2 * m := by
      intro j
      fin_cases j
      · change x 0 + x 1 + x 2 + x 3 + x 4 = 2 * m; omega
      · change x 1 + x 2 + x 3 + x 4 + x 0 = 2 * m; omega
      · change x 2 + x 3 + x 4 + x 0 + x 1 = 2 * m; omega
      · change x 3 + x 4 + x 0 + x 1 + x 2 = 2 * m; omega
      · change x 4 + x 0 + x 1 + x 2 + x 3 = 2 * m; omega
    have ball : ∀ i:Fin 5,2*s i<Fintype.card V := by intro i;rw[hm];have q:=hbig i;omega
    have spread : 20*(2*m)^2+250*F.card ≤ 25*(s 0^2+s 1^2+s 2^2+s 3^2+s 4^2) := by
      have q := hspread ball
      change 20*(Fintype.card V)^2+250*F.card ≤ 25*(∑i,s i^2) at q
      simpa only[hm,Fin.sum_univ_five] using q
    have hex : ∃ i : Fin 5, 25 * s i * (m - s i) + 50*F.card ≤ 4 * m ^ 2 := by
      rcases spread_five m (s 0) (s 1) (s 2) (s 3) (s 4) F.card hsum_s
          (le_of_lt (hbig 0)) (le_of_lt (hbig 1)) (le_of_lt (hbig 2))
          (le_of_lt (hbig 3)) (le_of_lt (hbig 4)) spread with h | h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    obtain ⟨i, hi_cs⟩ := hex
    have hsi_lt : s i < m := hbig i
    have hne02 : i ≠ i + 2 := by fin_cases i <;> decide
    by_cases hcmp : x (i + 2) ≤ x i
    · have h42 : i + 4 + 2 = i + 1 := by fin_cases i <;> decide
      have hne03 : i ≠ i + 3 := by fin_cases i <;> decide
      have hne23 : i + 2 ≠ i + 3 := by fin_cases i <;> decide
      have hle3 : m - s i ≤ (P (i + 3)).card := by
        have hrot := hsum_rot i
        have hlt4 : x (i + 4) + x (i + 1) < m := by
          have := hbig (i + 4)
          simpa only [s, h42] using this
        change m - (x i + x (i + 2)) ≤ x (i + 3)
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle3
      let S : Finset V := (P i ∪ P (i + 2)) ∪ T
      have hdisjT : Disjoint (P i ∪ P (i + 2)) T :=
        Finset.disjoint_union_left.mpr
          ⟨(hdisj i (i + 3) hne03).mono_right hTsub,
           (hdisj (i + 2) (i + 3) hne23).mono_right hTsub⟩
      have hScard : S.card = m := by
        dsimp only [S]
        rw [Finset.card_union_of_disjoint hdisjT,
            Finset.card_union_of_disjoint (hdisj i (i + 2) hne02), hTcard]
        change x i + x (i + 2) + (m - (x i + x (i + 2))) = m
        change x i + x (i + 2) < m at hsi_lt
        omega
      have hmemT : ∀ v ∈ S, φ v = i + 3 → v ∈ T := by
        intro v hv hφv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with huv | hvT
        · rcases Finset.mem_union.mp huv with hvi | hvi2
          · rw [hmemP] at hvi
            exact False.elim (hne03 (hvi.symm.trans hφv))
          · rw [hmemP] at hvi2
            exact False.elim (hne23 (hvi2.symm.trans hφv))
        · exact hvT
      have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ x (i + 2) * (m - s i) + F.card := by
        have hle := edges_edit G S (P (i + 2)) T F (by
          intro u hu v hv hadj
          rcases hφ u v hadj with dead | good
          · exact Or.inl dead
          apply Or.inr
          have hφu : φ u = i ∨ φ u = i + 2 ∨ φ u = i + 3 := by
            dsimp only [S] at hu
            rcases Finset.mem_union.mp hu with hui | huT
            · rcases Finset.mem_union.mp hui with h1 | h2
              · exact Or.inl ((hmemP i u).mp h1)
              · exact Or.inr (Or.inl ((hmemP (i + 2) u).mp h2))
            · exact Or.inr (Or.inr ((hmemP (i + 3) u).mp (hTsub huT)))
          have hφv : φ v = i ∨ φ v = i + 2 ∨ φ v = i + 3 := by
            dsimp only [S] at hv
            rcases Finset.mem_union.mp hv with hvi | hvT
            · rcases Finset.mem_union.mp hvi with h1 | h2
              · exact Or.inl ((hmemP i v).mp h1)
              · exact Or.inr (Or.inl ((hmemP (i + 2) v).mp h2))
            · exact Or.inr (Or.inr ((hmemP (i + 3) v).mp (hTsub hvT)))
          rcases fin5_adj_triple_right i (φ u) (φ v) hφu hφv good with
              ⟨hu2, hv3⟩ | ⟨hu3, hv2⟩
          · exact Or.inl ⟨(hmemP (i + 2) u).mpr hu2, hmemT v hv hv3⟩
          · exact Or.inr ⟨hmemT u hu hu3, (hmemP (i + 2) v).mpr hv2⟩)
        simpa only [x, hTcard] using hle
      refine ⟨(S : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset, hScard, hm]
        omega
      · rw [hm]
        have h2 : 50 * x (i + 2) ≤ 25 * s i := by
          change 50 * x (i + 2) ≤ 25 * (x i + x (i + 2))
          omega
        calc 50 * (G.induce (S : Set V)).edgeSet.ncard
            ≤ 50 * (x (i + 2) * (m - s i) + F.card) := Nat.mul_le_mul_left 50 hedg
          _ = (50 * x (i + 2)) * (m - s i) + 50*F.card := by ring
          _ ≤ (25 * s i) * (m - s i) + 50*F.card := Nat.add_le_add_right (Nat.mul_le_mul_right (m - s i) h2) _
          _ ≤ 4 * m ^ 2 := hi_cs
          _ = (2 * m) ^ 2 := by ring
    · have h12 : i + 1 + 2 = i + 3 := by fin_cases i <;> decide
      have hne04 : i ≠ i + 4 := by fin_cases i <;> decide
      have hne24 : i + 2 ≠ i + 4 := by fin_cases i <;> decide
      have hle4 : m - s i ≤ (P (i + 4)).card := by
        have hrot := hsum_rot i
        have hlt1 : x (i + 1) + x (i + 3) < m := by
          have := hbig (i + 1)
          simpa only [s, h12] using this
        change m - (x i + x (i + 2)) ≤ x (i + 4)
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle4
      let S : Finset V := (P i ∪ P (i + 2)) ∪ T
      have hdisjT : Disjoint (P i ∪ P (i + 2)) T :=
        Finset.disjoint_union_left.mpr
          ⟨(hdisj i (i + 4) hne04).mono_right hTsub,
           (hdisj (i + 2) (i + 4) hne24).mono_right hTsub⟩
      have hScard : S.card = m := by
        dsimp only [S]
        rw [Finset.card_union_of_disjoint hdisjT,
            Finset.card_union_of_disjoint (hdisj i (i + 2) hne02), hTcard]
        change x i + x (i + 2) + (m - (x i + x (i + 2))) = m
        change x i + x (i + 2) < m at hsi_lt
        omega
      have hmemT : ∀ v ∈ S, φ v = i + 4 → v ∈ T := by
        intro v hv hφv
        dsimp only [S] at hv
        rcases Finset.mem_union.mp hv with huv | hvT
        · rcases Finset.mem_union.mp huv with hvi | hvi2
          · rw [hmemP] at hvi
            exact False.elim (hne04 (hvi.symm.trans hφv))
          · rw [hmemP] at hvi2
            exact False.elim (hne24 (hvi2.symm.trans hφv))
        · exact hvT
      have hedg : (G.induce (S : Set V)).edgeSet.ncard ≤ x i * (m - s i) + F.card := by
        have hle := edges_edit G S (P i) T F (by
          intro u hu v hv hadj
          rcases hφ u v hadj with dead | good
          · exact Or.inl dead
          apply Or.inr
          have hφu : φ u = i ∨ φ u = i + 2 ∨ φ u = i + 4 := by
            dsimp only [S] at hu
            rcases Finset.mem_union.mp hu with hui | huT
            · rcases Finset.mem_union.mp hui with h1 | h2
              · exact Or.inl ((hmemP i u).mp h1)
              · exact Or.inr (Or.inl ((hmemP (i + 2) u).mp h2))
            · exact Or.inr (Or.inr ((hmemP (i + 4) u).mp (hTsub huT)))
          have hφv : φ v = i ∨ φ v = i + 2 ∨ φ v = i + 4 := by
            dsimp only [S] at hv
            rcases Finset.mem_union.mp hv with hvi | hvT
            · rcases Finset.mem_union.mp hvi with h1 | h2
              · exact Or.inl ((hmemP i v).mp h1)
              · exact Or.inr (Or.inl ((hmemP (i + 2) v).mp h2))
            · exact Or.inr (Or.inr ((hmemP (i + 4) v).mp (hTsub hvT)))
          rcases fin5_adj_triple_left i (φ u) (φ v) hφu hφv good with
              ⟨hu0, hv4⟩ | ⟨hu4, hv0⟩
          · exact Or.inl ⟨(hmemP i u).mpr hu0, hmemT v hv hv4⟩
          · exact Or.inr ⟨hmemT u hu hu4, (hmemP i v).mpr hv0⟩)
        simpa only [x, hTcard] using hle
      refine ⟨(S : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset, hScard, hm]
        omega
      · rw [hm]
        have h2 : 50 * x i ≤ 25 * s i := by
          change 50 * x i ≤ 25 * (x i + x (i + 2))
          omega
        calc 50 * (G.induce (S : Set V)).edgeSet.ncard
            ≤ 50 * (x i * (m - s i) + F.card) := Nat.mul_le_mul_left 50 hedg
          _ = (50 * x i) * (m - s i) + 50*F.card := by ring
          _ ≤ (25 * s i) * (m - s i) + 50*F.card := Nat.add_le_add_right (Nat.mul_le_mul_right (m - s i) h2) _
          _ ≤ 4 * m ^ 2 := hi_cs
          _ = (2 * m) ^ 2 := by ring



/-- Close pentagon models with balanced colour-pair weights. A genuine local stability question:
the matching, degree, independence, colouring and density conditions of the parent are not assumed. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (φ : V → Fin 5) (F : Finset (Sym2 V)),
    let s := (fun i : Fin 5 => ((Finset.univ : Finset V).filter fun v => φ v = i).card + ((Finset.univ : Finset V).filter fun v => φ v = i+2).card)
    G.CliqueFree 3 → 2 ∣ Fintype.card V →
    (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → 40000*F.card ≤ Fintype.card V^2 →
    (∀i : Fin 5, 2*s i < Fintype.card V) → (25 * (∑i, s i ^ 2) < 20 * (Fintype.card V)^2 + 250*F.card) → ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ (φ : V → Fin 5) (F : Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → Fintype.card V^2 < 40000*F.card) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1.H2 := by
  classical
  intro hn hf V _ G ht hd hc _hn5 hn8 hv he hi hext hp hm
  have hd2 : 2 ∣ Fintype.card V := dvd_trans (by norm_num) hd
  by_cases near : ∃ (φ:V→Fin 5) (F:Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) ∧ 40000*F.card ≤ Fintype.card V^2
  · obtain ⟨φ,F,hφ,hb⟩ := near
    let s := (fun i : Fin 5 => ((Finset.univ : Finset V).filter fun v => φ v = i).card + ((Finset.univ : Finset V).filter fun v => φ v = i+2).card)
    by_cases tight : (∀i : Fin 5, 2*s i < Fintype.card V) ∧ (25 * (∑i, s i ^ 2) < 20 * (Fintype.card V)^2 + 250*F.card)
    · exact hn V G φ F ht hd2 hφ hb tight.1 tight.2
    · apply c5_spread G hd2 φ F hφ (by omega)
      change (∀i : Fin 5,2*s i<Fintype.card V) → 20*(Fintype.card V)^2+250*F.card≤25*(∑i,s i^2)
      intro hno
      exact le_of_not_gt (fun z=>tight ⟨hno,z⟩)
  · apply hf V G ht hd hc _ hn8 hv he hi hext hp hm
    intro φ F hφ
    exact lt_of_not_ge (fun hb=>near ⟨φ,F,hφ,hb⟩)

end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2
