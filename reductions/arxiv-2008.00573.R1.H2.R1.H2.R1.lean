import OMAReductions.R_arxiv_2008_00573_R1_H2_R1

/-!
# Two more surgeries for an orientable map (case H2 of arxiv-2008.00573.R1.H2.R1)

Parent step H2 of arxiv-2008.00573.R1.H2.R1 asks to trade an orientable flag map for a
nonorientable one with the same vertex and face degrees, when some edge has the same face on both
sides but every such edge is a bridge. Fix a 2-colouring s of the flags. This file proves two
cutting-and-regluing moves and keeps only the cases where neither applies.

* Corner swap. Flags a and b of the same colour lie in one vertex and one face (the vertex meets the
  face at two corners). Re-pair move 1 so that a and b become partners (and their old partners too).
  The vertex and face orbits stay the same sets, by a colour-count argument. If a still reaches b
  after cutting the four changed links, the new map has no 2-colouring.
* Edge swap. Two edges both separate the same two different faces, through flags x and y of the same
  colour. Re-pair move 0 on the eight flags of the two edges so that x and y become partners. Vertex
  orbits are untouched and face orbits stay the same sets. If x still reaches y after cutting the old
  move-0 links of both edges, the new map has no 2-colouring.

In this case a corner pair always exists: an edge with one face on both sides puts that face twice
at each end of the edge, and both ends cannot have degree 1 unless the map is a single edge, which
n + m at most e rules out (argued on paper and checked by computer on 3031 maps, not proved in Lean;
the reduction does not depend on it). So the corner swap is always available here, and the hypotheses assume
every corner swap is separating. H1 is the case with no edge pair (two edges between the same two
different faces, through flags of one colour). H2 is the case where edge pairs exist but every one
is separating. Computer checks on random maps matched the cut condition exactly with nonorientability.

Source of the problem: arXiv 2008.00573. Proof written by Claude Code (AI), checked by Lean.
-/

namespace OMA.R_arxiv_2008_00573_R1_H2_R1_H2_R1

open OMA.S_arxiv_2008_00573 OMA.R_arxiv_2008_00573_R1_H2_R1

/-- Every corner swap is separating and there is no edge pair. -/
def H1 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
        ∀ (M : FlagMap e) (s : Flag e → Bool), HasDegrees M d t → (∀ i a, s (M.move i a) ≠ s a) →
          (∃ x, SameOrbit M.move {0, 1} x (M.move 2 x)) →
          (∀ x, SameOrbit M.move {0, 1} x (M.move 2 x) →
            ¬ Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
              ¬ (i = 0 ∧ (a = x ∨ a = M.move 0 x ∨ a = M.move 2 x ∨
                a = M.move 0 (M.move 2 x)))) x (M.move 0 x)) →
          (∀ a b, a ≠ b → s a = s b → SameOrbit M.move {1, 2} a b →
            SameOrbit M.move {0, 1} a b →
            ¬ Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
              ¬ (i = 1 ∧ (c = a ∨ c = M.move 1 a ∨ c = b ∨ c = M.move 1 b))) a b) →
          (∀ x y, x ≠ y → s x = s y → SameOrbit M.move {0, 1} x y →
            ¬ SameOrbit M.move {0, 1} x (M.move 2 x) →
            ¬ SameOrbit M.move {0, 1} (M.move 2 x) (M.move 2 y)) →
          ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M'

/-- Edge pairs exist, and every corner swap and edge swap is separating. -/
def H2 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
        ∀ (M : FlagMap e) (s : Flag e → Bool), HasDegrees M d t → (∀ i a, s (M.move i a) ≠ s a) →
          (∃ x, SameOrbit M.move {0, 1} x (M.move 2 x)) →
          (∀ x, SameOrbit M.move {0, 1} x (M.move 2 x) →
            ¬ Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
              ¬ (i = 0 ∧ (a = x ∨ a = M.move 0 x ∨ a = M.move 2 x ∨
                a = M.move 0 (M.move 2 x)))) x (M.move 0 x)) →
          (∃ x y, x ≠ y ∧ s x = s y ∧ SameOrbit M.move {0, 1} x y ∧
            ¬ SameOrbit M.move {0, 1} x (M.move 2 x) ∧
            SameOrbit M.move {0, 1} (M.move 2 x) (M.move 2 y)) →
          (∀ a b, a ≠ b → s a = s b → SameOrbit M.move {1, 2} a b →
            SameOrbit M.move {0, 1} a b →
            ¬ Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
              ¬ (i = 1 ∧ (c = a ∨ c = M.move 1 a ∨ c = b ∨ c = M.move 1 b))) a b) →
          (∀ x y, x ≠ y → s x = s y → SameOrbit M.move {0, 1} x y →
            ¬ SameOrbit M.move {0, 1} x (M.move 2 x) →
            SameOrbit M.move {0, 1} (M.move 2 x) (M.move 2 y) →
            ¬ Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
              ¬ (i = 0 ∧ (c = x ∨ c = M.move 0 x ∨ c = M.move 2 x ∨ c = M.move 0 (M.move 2 x) ∨
                c = y ∨ c = M.move 0 y ∨ c = M.move 2 y ∨ c = M.move 0 (M.move 2 y)))) x y) →
          ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M'

theorem bool_aux4 : ∀ u v w t : Bool, (u = w ↔ v = t) → v ≠ u → w = t → False := by decide

theorem sameOrbit_mono {e : ℕ} (mv : Fin 3 → Flag e → Flag e) {I J : Finset (Fin 3)}
    (h : I ⊆ J) {a b : Flag e} (hab : SameOrbit mv I a b) : SameOrbit mv J a b := by
  unfold SameOrbit at *
  refine rtg_lift (fun c d hcd => ?_) hab
  obtain ⟨i, hi, rfl⟩ := hcd
  exact Relation.ReflTransGen.single ⟨i, h hi, rfl⟩

theorem sameOrbit_single {e : ℕ} (mv : Fin 3 → Flag e → Flag e) {I : Finset (Fin 3)}
    {i : Fin 3} (hi : i ∈ I) {a b : Flag e} (h : mv i a = b) : SameOrbit mv I a b :=
  Relation.ReflTransGen.single ⟨i, hi, h⟩

theorem not_orientable_of_cut {e : ℕ} (M M' : FlagMap e) (s : Flag e → Bool)
    (hs : ∀ i c, s (M.move i c) ≠ s c) (B : Fin 3 → Flag e → Prop)
    (hagree : ∀ i c, ¬ B i c → M'.move i c = M.move i c) {p q : Flag e}
    (hpq : Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧ ¬ B i c) p q)
    (j : Fin 3) (hj : M'.move j p = q) (hcol : s p = s q) : ¬ IsOrientable M' := by
  rintro ⟨s', hs'⟩
  have prop : (s' p = s p ↔ s' q = s q) := by
    refine rtg_invariant (fun a => s' a = s a) (fun c d hcd => ?_) hpq
    obtain ⟨i, rfl, hi⟩ := hcd
    have a1 : s' (M.move i c) ≠ s' c := by rw [← hagree i c hi]; exact hs' i c
    exact bool_aux2 _ _ _ _ a1 (hs i c)
  have h2 : s' q ≠ s' p := by rw [← hj]; exact hs' j p
  exact bool_aux4 _ _ _ _ prop h2 hcol

/-- The sign-sum argument: after changing move j near a, b, the flag a still reaches old a. -/
theorem orbit_key {e : ℕ} (mv : Fin 3 → Flag e → Flag e) (I : Finset (Fin 3)) (j k : Fin 3)
    (hjI : j ∈ I) (hkI : k ∈ I)
    (s : Flag e → Bool) (old : Flag e → Flag e) (hinvo : ∀ c, old (old c) = c)
    (hfo : ∀ c, old c ≠ c) (hso : ∀ c, s (old c) ≠ s c)
    (hinvk : ∀ c, mv k (mv k c) = c) (hfk : ∀ c, mv k c ≠ c) (hsk : ∀ c, s (mv k c) ≠ s c)
    (a b : Flag e) (hab : a ≠ b) (hcol : s a = s b) (hja : mv j a = b)
    (hjb : mv j (old b) = old a)
    (hjo : ∀ c, SameOrbit mv I a c → c ≠ a → c ≠ b → c ≠ old a → c ≠ old b → mv j c = old c) :
    SameOrbit mv I a (old a) := by
  classical
  by_contra hk
  have hb : SameOrbit mv I a b := sameOrbit_single mv hjI hja
  have hk2 : ¬ SameOrbit mv I a (old b) := by
    intro h
    exact hk (by rw [← hjb]; exact Relation.ReflTransGen.tail h ⟨j, hjI, rfl⟩)
  set A := Finset.univ.filter (fun c => SameOrbit mv I a c) with hAdef
  have memA : ∀ c, c ∈ A ↔ SameOrbit mv I a c := by intro c; simp [hAdef]
  let σ : Flag e → ℤ := fun c => if s c then 1 else -1
  have hσ : ∀ c d, s d ≠ s c → σ c + σ d = 0 := by
    intro c d hcd
    simp only [σ]
    cases hc : s c <;> cases hd : s d <;> simp_all
  have hA : ∑ c ∈ A, σ c = 0 := by
    refine Finset.sum_involution (fun c _ => mv k c) (fun c _ => hσ _ _ (hsk c))
      (fun c _ _ => hfk c) (fun c hc => ?_) (fun c _ => hinvk c)
    rw [memA] at hc ⊢
    exact Relation.ReflTransGen.tail hc ⟨k, hkI, rfl⟩
  have hN : ∑ c ∈ A.filter (fun c => ¬ (c = a ∨ c = b)), σ c = 0 := by
    refine Finset.sum_involution (fun c _ => old c) (fun c _ => hσ _ _ (hso c))
      (fun c _ _ => hfo c) (fun c hc => ?_) (fun c _ => hinvo c)
    rw [Finset.mem_filter, memA] at hc ⊢
    obtain ⟨hc1, hc2⟩ := hc
    have hca : c ≠ a := fun h => hc2 (Or.inl h)
    have hcb : c ≠ b := fun h => hc2 (Or.inr h)
    have hcoa : c ≠ old a := fun h => hk (by rw [← h]; exact hc1)
    have hcob : c ≠ old b := fun h => hk2 (by rw [← h]; exact hc1)
    refine ⟨?_, ?_⟩
    · rw [← hjo c hc1 hca hcb hcoa hcob]
      exact Relation.ReflTransGen.tail hc1 ⟨j, hjI, rfl⟩
    · rintro (h | h)
      · exact hcoa (by rw [← h, hinvo])
      · exact hcob (by rw [← h, hinvo])
  have hAE : A.filter (fun c => c = a ∨ c = b) = {a, b} := by
    ext c
    rw [Finset.mem_filter, memA, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (h | h)
      · rw [h]; exact ⟨Relation.ReflTransGen.refl, Or.inl rfl⟩
      · rw [h]; exact ⟨hb, Or.inr rfl⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not A (fun c => c = a ∨ c = b) σ
  rw [hA, hAE, Finset.sum_pair hab, hN, add_zero] at hsplit
  simp only [σ, hcol] at hsplit
  cases hx : s b <;> simp [hx] at hsplit

/-- Swap two corners a, b of the same vertex and the same face (same colour): move 1 becomes
a ↔ b and (move 1 a) ↔ (move 1 b). Vertex and face orbits are unchanged as sets; if a still
reaches b after cutting the two old corners, the new map is not orientable. -/
theorem cornerSwap {e : ℕ} (M : FlagMap e) (s : Flag e → Bool) (hs : ∀ i c, s (M.move i c) ≠ s c)
    (a b : Flag e) (hab : a ≠ b) (hcol : s a = s b)
    (hv : SameOrbit M.move {1, 2} a b) (hf : SameOrbit M.move {0, 1} a b)
    (hcut : Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
        ¬ (i = 1 ∧ (c = a ∨ c = M.move 1 a ∨ c = b ∨ c = M.move 1 b))) a b) :
    ∃ M' : FlagMap e, (∀ c d, SameOrbit M'.move {1, 2} c d ↔ SameOrbit M.move {1, 2} c d) ∧
      (∀ c d, SameOrbit M'.move {0, 1} c d ↔ SameOrbit M.move {0, 1} c d) ∧
      ¬ IsOrientable M' := by
  classical
  have inv : ∀ i c, M.move i (M.move i c) = c := fun i c => M.involutive i c
  obtain ⟨a1, ha1⟩ : ∃ z, M.move 1 a = z := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ z, M.move 1 b = z := ⟨_, rfl⟩
  have ha1' : M.move 1 a1 = a := by rw [← ha1, inv]
  have hb1' : M.move 1 b1 = b := by rw [← hb1, inv]
  rw [ha1, hb1] at hcut
  have hsa1 : s a1 ≠ s a := by rw [← ha1]; exact hs 1 a
  have hsb1 : s b1 ≠ s b := by rw [← hb1]; exact hs 1 b
  have n1 : a ≠ a1 := fun h => M.noFixedPoint 1 a (by rw [ha1, h])
  have n2 : b ≠ b1 := fun h => M.noFixedPoint 1 b (by rw [hb1, h])
  have n3 : a ≠ b1 := fun h => hsb1 (by rw [← h, hcol])
  have n4 : a1 ≠ b := fun h => hsa1 (by rw [h, hcol])
  have n5 : a1 ≠ b1 := fun h => hab (by rw [← ha1', ← hb1', h])
  obtain ⟨mv, hm1a, hm1b, hm1a1, hm1b1, hm1o, hne⟩ : ∃ mv : Fin 3 → Flag e → Flag e,
      mv 1 a = b ∧ mv 1 b = a ∧ mv 1 a1 = b1 ∧ mv 1 b1 = a1 ∧
      (∀ c, c ≠ a → c ≠ b → c ≠ a1 → c ≠ b1 → mv 1 c = M.move 1 c) ∧
      (∀ i c, i ≠ 1 → mv i c = M.move i c) := by
    refine ⟨fun i c => if i = 1 then (if c = a then b else if c = b then a else
      if c = a1 then b1 else if c = b1 then a1 else M.move 1 c) else M.move i c,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp [hab.symm]
    · simp [n1.symm, n4]
    · simp [n3.symm, n2.symm, n5.symm]
    · intro c h1 h2 h3 h4; simp [h1, h2, h3, h4]
    · intro i c hi; simp [hi]
  have h2 : ∀ c, mv 2 c = M.move 2 c := fun c => hne 2 c (by decide)
  have h0 : ∀ c, mv 0 c = M.move 0 c := fun c => hne 0 c (by decide)
  -- the image of a flag outside the four under old move 1 stays outside
  have out : ∀ c, c ≠ a → c ≠ b → c ≠ a1 → c ≠ b1 →
      (M.move 1 c ≠ a ∧ M.move 1 c ≠ b ∧ M.move 1 c ≠ a1 ∧ M.move 1 c ≠ b1) := by
    intro c h1 h2 h3 h4
    refine ⟨fun h => h3 ?_, fun h => h4 ?_, fun h => h1 ?_, fun h => h2 ?_⟩
    · rw [← ha1, ← h, inv]
    · rw [← hb1, ← h, inv]
    · rw [← ha1', ← h, inv]
    · rw [← hb1', ← h, inv]
  have hinv' : ∀ i, Function.Involutive (mv i) := by
    intro i c
    by_cases hi : i = 1
    · subst hi
      by_cases h1 : c = a
      · rw [h1, hm1a, hm1b]
      by_cases h2 : c = b
      · rw [h2, hm1b, hm1a]
      by_cases h3 : c = a1
      · rw [h3, hm1a1, hm1b1]
      by_cases h4 : c = b1
      · rw [h4, hm1b1, hm1a1]
      obtain ⟨o1, o2, o3, o4⟩ := out c h1 h2 h3 h4
      rw [hm1o c h1 h2 h3 h4, hm1o _ o1 o2 o3 o4, inv]
    · rw [hne i c hi, hne i _ hi, inv]
  have hnfp' : ∀ i c, mv i c ≠ c := by
    intro i c
    by_cases hi : i = 1
    · subst hi
      by_cases h1 : c = a
      · rw [h1, hm1a]; exact hab.symm
      by_cases h2 : c = b
      · rw [h2, hm1b]; exact hab
      by_cases h3 : c = a1
      · rw [h3, hm1a1]; exact n5.symm
      by_cases h4 : c = b1
      · rw [h4, hm1b1]; exact n5
      rw [hm1o c h1 h2 h3 h4]; exact M.noFixedPoint 1 c
    · rw [hne i c hi]; exact M.noFixedPoint i c
  have hcomm' : ∀ c, mv 0 (mv 2 c) = mv 2 (mv 0 c) := by
    intro c; rw [h0, h2, h0, h2]; exact M.commute c
  have hfour' : ∀ c, mv 0 (mv 2 c) ≠ c := by
    intro c; rw [h2, h0]; exact M.edgeOrbitSizeFour c
  -- the two key facts
  have key : ∀ (I : Finset (Fin 3)) (k : Fin 3), (1 : Fin 3) ∈ I → k ∈ I → k ≠ 1 →
      SameOrbit mv I a a1 := by
    intro I k h1I hkI hk1
    have r := orbit_key mv I 1 k h1I hkI s (M.move 1) (inv 1) (M.noFixedPoint 1) (hs 1)
      (fun c => by rw [hne k c hk1, hne k _ hk1, inv])
      (fun c => by rw [hne k c hk1]; exact M.noFixedPoint k c)
      (fun c => by rw [hne k c hk1]; exact hs k c)
      a b hab hcol hm1a (by rw [hb1, ha1]; exact hm1b1)
      (fun c _ h1 h2 h3 h4 => hm1o c h1 h2 (by rw [← ha1]; exact h3) (by rw [← hb1]; exact h4))
    rwa [ha1] at r
  have stepNew : ∀ I : Finset (Fin 3), (1 : Fin 3) ∈ I → SameOrbit mv I a a1 →
      ∀ i ∈ I, ∀ c, SameOrbit mv I c (M.move i c) := by
    intro I h1I kI i hi c
    by_cases hi1 : i = 1
    · subst hi1
      by_cases h1 : c = a
      · rw [h1, ha1]; exact kI
      by_cases h3 : c = a1
      · rw [h3, ha1']; exact sameOrbit_symm mv hinv' I kI
      by_cases h2 : c = b
      · rw [h2, hb1]
        exact ((sameOrbit_single mv h1I hm1b).trans kI).trans (sameOrbit_single mv h1I hm1a1)
      by_cases h4 : c = b1
      · rw [h4, hb1']
        exact ((sameOrbit_single mv h1I hm1b1).trans (sameOrbit_symm mv hinv' I kI)).trans
          (sameOrbit_single mv h1I hm1a)
      rw [← hm1o c h1 h2 h3 h4]; exact sameOrbit_single mv h1I rfl
    · rw [← hne i c hi1]; exact sameOrbit_single mv hi rfl
  have stepOld : ∀ I : Finset (Fin 3), (1 : Fin 3) ∈ I → SameOrbit M.move I a b →
      ∀ i ∈ I, ∀ c, SameOrbit M.move I c (mv i c) := by
    intro I h1I oI i hi c
    by_cases hi1 : i = 1
    · subst hi1
      have ea : SameOrbit M.move I a1 a := sameOrbit_single M.move h1I ha1'
      have eb : SameOrbit M.move I b b1 := sameOrbit_single M.move h1I hb1
      by_cases h1 : c = a
      · rw [h1, hm1a]; exact oI
      by_cases h2 : c = b
      · rw [h2, hm1b]; exact sameOrbit_symm M.move M.involutive I oI
      by_cases h3 : c = a1
      · rw [h3, hm1a1]; exact (ea.trans oI).trans eb
      by_cases h4 : c = b1
      · rw [h4, hm1b1]
        exact sameOrbit_symm M.move M.involutive I ((ea.trans oI).trans eb)
      rw [hm1o c h1 h2 h3 h4]; exact sameOrbit_single M.move h1I rfl
    · rw [hne i c hi1]; exact sameOrbit_single M.move hi rfl
  have kuniv : SameOrbit mv Finset.univ a a1 :=
    sameOrbit_mono mv (Finset.subset_univ _) (key {1, 2} 2 (by decide) (by decide) (by decide))
  have hconn' : ∀ c d, SameOrbit mv Finset.univ c d := by
    intro c d
    refine rtg_lift (fun c d hcd => ?_) (M.connected c d)
    obtain ⟨i, -, rfl⟩ := hcd
    exact stepNew Finset.univ (Finset.mem_univ _) kuniv i (Finset.mem_univ _) c
  let M' : FlagMap e := ⟨mv, hinv', hnfp', hcomm', hfour', hconn'⟩
  have iffI : ∀ I : Finset (Fin 3), (1 : Fin 3) ∈ I → SameOrbit mv I a a1 →
      SameOrbit M.move I a b → ∀ c d, (SameOrbit mv I c d ↔ SameOrbit M.move I c d) := by
    intro I h1I kI oI c d
    constructor
    · intro h
      refine rtg_lift (fun c d hcd => ?_) h
      obtain ⟨i, hi, rfl⟩ := hcd
      exact stepOld I h1I oI i hi c
    · intro h
      refine rtg_lift (fun c d hcd => ?_) h
      obtain ⟨i, hi, rfl⟩ := hcd
      exact stepNew I h1I kI i hi c
  refine ⟨M', iffI {1, 2} (by decide) (key {1, 2} 2 (by decide) (by decide) (by decide)) hv,
    iffI {0, 1} (by decide) (key {0, 1} 0 (by decide) (by decide) (by decide)) hf, ?_⟩
  refine not_orientable_of_cut M M' s hs
    (fun i c => i = 1 ∧ (c = a ∨ c = a1 ∨ c = b ∨ c = b1)) (fun i c hB => ?_) hcut 1 hm1a hcol
  show mv i c = M.move i c
  by_cases hi : i = 1
  · subst hi
    have hc : ¬ (c = a ∨ c = a1 ∨ c = b ∨ c = b1) := fun h => hB ⟨rfl, h⟩
    simp only [not_or] at hc
    exact hm1o c hc.1 hc.2.2.1 hc.2.1 hc.2.2.2
  · exact hne i c hi

/-- Swap two edges that both separate the same two different faces: flags x, y of the two
edges lie in one face, with the same colour, and their move-2 partners lie in another face.
Move 0 is re-paired so that x ↔ y (and correspondingly on the other three flags of each edge).
Vertex orbits are untouched, face orbits are unchanged as sets, and if x still reaches y after
cutting the old move-0 links of both edges, the new map is not orientable. -/
theorem edgeSwap {e : ℕ} (M : FlagMap e) (s : Flag e → Bool) (hs : ∀ i c, s (M.move i c) ≠ s c)
    (x y : Flag e) (hxy : x ≠ y) (hcol : s x = s y)
    (hf1 : SameOrbit M.move {0, 1} x y)
    (hf2 : SameOrbit M.move {0, 1} (M.move 2 x) (M.move 2 y))
    (hdist : ¬ SameOrbit M.move {0, 1} x (M.move 2 x))
    (hcut : Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
        ¬ (i = 0 ∧ (c = x ∨ c = M.move 0 x ∨ c = M.move 2 x ∨ c = M.move 0 (M.move 2 x) ∨
          c = y ∨ c = M.move 0 y ∨ c = M.move 2 y ∨ c = M.move 0 (M.move 2 y)))) x y) :
    ∃ M' : FlagMap e, (∀ c d, SameOrbit M'.move {1, 2} c d ↔ SameOrbit M.move {1, 2} c d) ∧
      (∀ c d, SameOrbit M'.move {0, 1} c d ↔ SameOrbit M.move {0, 1} c d) ∧
      ¬ IsOrientable M' := by
  classical
  have inv : ∀ i c, M.move i (M.move i c) = c := fun i c => M.involutive i c
  have comm : ∀ c, M.move 0 (M.move 2 c) = M.move 2 (M.move 0 c) := M.commute
  obtain ⟨x0, hx0⟩ : ∃ z, M.move 0 x = z := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ z, M.move 2 x = z := ⟨_, rfl⟩
  obtain ⟨x02, hx02⟩ : ∃ z, M.move 0 x2 = z := ⟨_, rfl⟩
  obtain ⟨y0, hy0⟩ : ∃ z, M.move 0 y = z := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ z, M.move 2 y = z := ⟨_, rfl⟩
  obtain ⟨y02, hy02⟩ : ∃ z, M.move 0 y2 = z := ⟨_, rfl⟩
  rw [hx2, hy2] at hf2 hcut
  rw [hx2] at hdist
  rw [hx02, hy02, hx0, hy0] at hcut
  -- relations among the eight flags
  have rx0 : M.move 0 x0 = x := by rw [← hx0, inv]
  have rx2 : M.move 2 x2 = x := by rw [← hx2, inv]
  have rx02 : M.move 0 x02 = x2 := by rw [← hx02, inv]
  have rx0' : M.move 2 x0 = x02 := by rw [← hx0, ← comm, hx2, hx02]
  have rx02' : M.move 2 x02 = x0 := by rw [← rx0', inv]
  have ry0 : M.move 0 y0 = y := by rw [← hy0, inv]
  have ry2 : M.move 2 y2 = y := by rw [← hy2, inv]
  have ry02 : M.move 0 y02 = y2 := by rw [← hy02, inv]
  have ry0' : M.move 2 y0 = y02 := by rw [← hy0, ← comm, hy2, hy02]
  have ry02' : M.move 2 y02 = y0 := by rw [← ry0', inv]
  -- colours
  have sx0 : s x0 ≠ s x := by rw [← hx0]; exact hs 0 x
  have sx2 : s x2 ≠ s x := by rw [← hx2]; exact hs 2 x
  have sx02 : s x02 ≠ s x2 := by rw [← hx02]; exact hs 0 x2
  have sy0 : s y0 ≠ s y := by rw [← hy0]; exact hs 0 y
  have sy2 : s y2 ≠ s y := by rw [← hy2]; exact hs 2 y
  have sy02 : s y02 ≠ s y2 := by rw [← hy02]; exact hs 0 y2
  have bne : ∀ p q : Bool, q ≠ p → p ≠ q := fun p q h => fun h' => h h'.symm
  have cx02 : s x02 = s x := bool_aux1 _ _ _ sx2 sx02
  have cy02 : s y02 = s y := bool_aux1 _ _ _ sy2 sy02
  have cx2y2 : s x2 = s y2 :=
    (bool_aux1 (s y2) (s x) (s x2) (by rw [hcol]; exact bne _ _ sy2) sx2)
  -- old face facts
  have fx0 : SameOrbit M.move {0, 1} x x0 := sameOrbit_single M.move (by decide) hx0
  have fy0 : SameOrbit M.move {0, 1} x y0 := hf1.trans (sameOrbit_single M.move (by decide) hy0)
  have gx02 : SameOrbit M.move {0, 1} x2 x02 := sameOrbit_single M.move (by decide) hx02
  have gy02 : SameOrbit M.move {0, 1} x2 y02 :=
    hf2.trans (sameOrbit_single M.move (by decide) hy02)
  have sep : ∀ p q, SameOrbit M.move {0, 1} x p → SameOrbit M.move {0, 1} x2 q → p ≠ q := by
    intro p q hp hq h
    rw [h] at hp
    exact hdist (hp.trans (sameOrbit_symm M.move M.involutive _ hq))
  have refl0 : SameOrbit M.move {0, 1} x x := Relation.ReflTransGen.refl
  have refl2 : SameOrbit M.move {0, 1} x2 x2 := Relation.ReflTransGen.refl
  -- the 28 distinctness facts
  have d01 : x ≠ y := hxy
  have d02 : x ≠ x0 := fun h => M.noFixedPoint 0 x (by rw [hx0, h])
  have d03 : x ≠ y0 := fun h => sy0 (by rw [← h, hcol])
  have d04 : x ≠ x2 := sep _ _ refl0 refl2
  have d05 : x ≠ y2 := sep _ _ refl0 hf2
  have d06 : x ≠ x02 := sep _ _ refl0 gx02
  have d07 : x ≠ y02 := sep _ _ refl0 gy02
  have d12 : y ≠ x0 := fun h => sx0 (by rw [← h, hcol])
  have d13 : y ≠ y0 := fun h => M.noFixedPoint 0 y (by rw [hy0, h])
  have d14 : y ≠ x2 := sep _ _ hf1 refl2
  have d15 : y ≠ y2 := sep _ _ hf1 hf2
  have d16 : y ≠ x02 := sep _ _ hf1 gx02
  have d17 : y ≠ y02 := sep _ _ hf1 gy02
  have d23 : x0 ≠ y0 := fun h => hxy (by rw [← rx0, ← ry0, h])
  have d24 : x0 ≠ x2 := sep _ _ fx0 refl2
  have d25 : x0 ≠ y2 := sep _ _ fx0 hf2
  have d26 : x0 ≠ x02 := sep _ _ fx0 gx02
  have d27 : x0 ≠ y02 := sep _ _ fx0 gy02
  have d34 : y0 ≠ x2 := sep _ _ fy0 refl2
  have d35 : y0 ≠ y2 := sep _ _ fy0 hf2
  have d36 : y0 ≠ x02 := sep _ _ fy0 gx02
  have d37 : y0 ≠ y02 := sep _ _ fy0 gy02
  have d45 : x2 ≠ y2 := fun h => hxy (by rw [← rx2, ← ry2, h])
  have d46 : x2 ≠ x02 := fun h => M.noFixedPoint 0 x2 (by rw [hx02, h])
  have d47 : x2 ≠ y02 := fun h => sx2 (by rw [h, cy02, hcol])
  have d56 : y2 ≠ x02 := fun h => sy2 (by rw [h, cx02, hcol])
  have d57 : y2 ≠ y02 := fun h => M.noFixedPoint 0 y2 (by rw [hy02, h])
  have d67 : x02 ≠ y02 := fun h => d45 (by rw [← rx02, ← ry02, h])
  -- the new move 0
  obtain ⟨m, hm⟩ : ∃ f : Flag e → Flag e, f = fun c =>
      if c = x then y else if c = y then x else if c = x0 then y0 else if c = y0 then x0 else
      if c = x2 then y2 else if c = y2 then x2 else if c = x02 then y02 else
      if c = y02 then x02 else M.move 0 c := ⟨_, rfl⟩
  have e1 : m x = y := by simp [hm]
  have e2 : m y = x := by simp [hm, d01.symm]
  have e3 : m x0 = y0 := by simp [hm, d02.symm, d12.symm]
  have e4 : m y0 = x0 := by simp [hm, d03.symm, d13.symm, d23.symm]
  have e5 : m x2 = y2 := by simp [hm, d04.symm, d14.symm, d24.symm, d34.symm]
  have e6 : m y2 = x2 := by simp [hm, d05.symm, d15.symm, d25.symm, d35.symm, d45.symm]
  have e7 : m x02 = y02 := by
    simp [hm, d06.symm, d16.symm, d26.symm, d36.symm, d46.symm, d56.symm]
  have e8 : m y02 = x02 := by
    simp [hm, d07.symm, d17.symm, d27.symm, d37.symm, d47.symm, d57.symm, d67.symm]
  have eo : ∀ c, c ≠ x → c ≠ y → c ≠ x0 → c ≠ y0 → c ≠ x2 → c ≠ y2 → c ≠ x02 → c ≠ y02 →
      m c = M.move 0 c := by
    intro c h1 h2 h3 h4 h5 h6 h7 h8; simp [hm, h1, h2, h3, h4, h5, h6, h7, h8]
  -- outside flags stay outside under the old moves 0 and 2
  have out0 : ∀ c, c ≠ x → c ≠ y → c ≠ x0 → c ≠ y0 → c ≠ x2 → c ≠ y2 → c ≠ x02 → c ≠ y02 →
      (M.move 0 c ≠ x ∧ M.move 0 c ≠ y ∧ M.move 0 c ≠ x0 ∧ M.move 0 c ≠ y0 ∧
        M.move 0 c ≠ x2 ∧ M.move 0 c ≠ y2 ∧ M.move 0 c ≠ x02 ∧ M.move 0 c ≠ y02) := by
    intro c h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨fun h => h3 ?_, fun h => h4 ?_, fun h => h1 ?_, fun h => h2 ?_,
      fun h => h7 ?_, fun h => h8 ?_, fun h => h5 ?_, fun h => h6 ?_⟩ <;>
      first
      | (rw [← hx0, ← h, inv]) | (rw [← hy0, ← h, inv]) | (rw [← rx0, ← h, inv])
      | (rw [← ry0, ← h, inv]) | (rw [← hx02, ← h, inv]) | (rw [← hy02, ← h, inv])
      | (rw [← rx02, ← h, inv]) | (rw [← ry02, ← h, inv])
  have out2 : ∀ c, c ≠ x → c ≠ y → c ≠ x0 → c ≠ y0 → c ≠ x2 → c ≠ y2 → c ≠ x02 → c ≠ y02 →
      (M.move 2 c ≠ x ∧ M.move 2 c ≠ y ∧ M.move 2 c ≠ x0 ∧ M.move 2 c ≠ y0 ∧
        M.move 2 c ≠ x2 ∧ M.move 2 c ≠ y2 ∧ M.move 2 c ≠ x02 ∧ M.move 2 c ≠ y02) := by
    intro c h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨fun h => h5 ?_, fun h => h6 ?_, fun h => h7 ?_, fun h => h8 ?_,
      fun h => h1 ?_, fun h => h2 ?_, fun h => h3 ?_, fun h => h4 ?_⟩ <;>
      first
      | (rw [← hx2, ← h, inv]) | (rw [← hy2, ← h, inv]) | (rw [← rx0', ← h, inv])
      | (rw [← ry0', ← h, inv]) | (rw [← rx2, ← h, inv]) | (rw [← ry2, ← h, inv])
      | (rw [← rx02', ← h, inv]) | (rw [← ry02', ← h, inv])
  obtain ⟨mv, hm0, hne⟩ : ∃ mv : Fin 3 → Flag e → Flag e, mv 0 = m ∧
      ∀ i c, i ≠ 0 → mv i c = M.move i c :=
    ⟨fun i c => if i = 0 then m c else M.move i c, by funext c; simp,
      fun i c hi => by simp [hi]⟩
  have h1 : ∀ c, mv 1 c = M.move 1 c := fun c => hne 1 c (by decide)
  have h2 : ∀ c, mv 2 c = M.move 2 c := fun c => hne 2 c (by decide)
  have hinv' : ∀ i, Function.Involutive (mv i) := by
    intro i c
    by_cases hi : i = 0
    · subst hi
      rw [hm0]
      by_cases c1 : c = x
      · rw [c1, e1, e2]
      by_cases c2 : c = y
      · rw [c2, e2, e1]
      by_cases c3 : c = x0
      · rw [c3, e3, e4]
      by_cases c4 : c = y0
      · rw [c4, e4, e3]
      by_cases c5 : c = x2
      · rw [c5, e5, e6]
      by_cases c6 : c = y2
      · rw [c6, e6, e5]
      by_cases c7 : c = x02
      · rw [c7, e7, e8]
      by_cases c8 : c = y02
      · rw [c8, e8, e7]
      obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := out0 c c1 c2 c3 c4 c5 c6 c7 c8
      rw [eo c c1 c2 c3 c4 c5 c6 c7 c8, eo _ o1 o2 o3 o4 o5 o6 o7 o8, inv]
    · rw [hne i c hi, hne i _ hi, inv]
  have hnfp' : ∀ i c, mv i c ≠ c := by
    intro i c
    by_cases hi : i = 0
    · subst hi
      rw [hm0]
      by_cases c1 : c = x
      · rw [c1, e1]; exact d01.symm
      by_cases c2 : c = y
      · rw [c2, e2]; exact d01
      by_cases c3 : c = x0
      · rw [c3, e3]; exact d23.symm
      by_cases c4 : c = y0
      · rw [c4, e4]; exact d23
      by_cases c5 : c = x2
      · rw [c5, e5]; exact d45.symm
      by_cases c6 : c = y2
      · rw [c6, e6]; exact d45
      by_cases c7 : c = x02
      · rw [c7, e7]; exact d67.symm
      by_cases c8 : c = y02
      · rw [c8, e8]; exact d67
      rw [eo c c1 c2 c3 c4 c5 c6 c7 c8]; exact M.noFixedPoint 0 c
    · rw [hne i c hi]; exact M.noFixedPoint i c
  have hcomm' : ∀ c, mv 0 (mv 2 c) = mv 2 (mv 0 c) := by
    intro c
    rw [h2, h2, hm0]
    by_cases c1 : c = x
    · rw [c1, hx2, e5, e1, hy2]
    by_cases c2 : c = y
    · rw [c2, hy2, e6, e2, hx2]
    by_cases c3 : c = x0
    · rw [c3, rx0', e7, e3, ry0']
    by_cases c4 : c = y0
    · rw [c4, ry0', e8, e4, rx0']
    by_cases c5 : c = x2
    · rw [c5, rx2, e1, e5, ry2]
    by_cases c6 : c = y2
    · rw [c6, ry2, e2, e6, rx2]
    by_cases c7 : c = x02
    · rw [c7, rx02', e3, e7, ry02']
    by_cases c8 : c = y02
    · rw [c8, ry02', e4, e8, rx02']
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := out2 c c1 c2 c3 c4 c5 c6 c7 c8
    rw [eo c c1 c2 c3 c4 c5 c6 c7 c8, eo _ o1 o2 o3 o4 o5 o6 o7 o8]
    exact comm c
  have hfour' : ∀ c, mv 0 (mv 2 c) ≠ c := by
    intro c
    rw [h2, hm0]
    by_cases c1 : c = x
    · rw [c1, hx2, e5]; exact d05.symm
    by_cases c2 : c = y
    · rw [c2, hy2, e6]; exact d14.symm
    by_cases c3 : c = x0
    · rw [c3, rx0', e7]; exact d27.symm
    by_cases c4 : c = y0
    · rw [c4, ry0', e8]; exact d36.symm
    by_cases c5 : c = x2
    · rw [c5, rx2, e1]; exact d14
    by_cases c6 : c = y2
    · rw [c6, ry2, e2]; exact d05
    by_cases c7 : c = x02
    · rw [c7, rx02', e3]; exact d36
    by_cases c8 : c = y02
    · rw [c8, ry02', e4]; exact d27
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := out2 c c1 c2 c3 c4 c5 c6 c7 c8
    rw [eo _ o1 o2 o3 o4 o5 o6 o7 o8]
    exact M.edgeOrbitSizeFour c
  -- new face links stay inside old faces
  have m01 : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have m11 : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have symmO : ∀ {p q}, SameOrbit M.move {0, 1} p q → SameOrbit M.move {0, 1} q p :=
    fun h => sameOrbit_symm M.move M.involutive _ h
  have fx0y0 : SameOrbit M.move {0, 1} x0 y0 := (symmO fx0).trans fy0
  have gx02y02 : SameOrbit M.move {0, 1} x02 y02 := (symmO gx02).trans gy02
  have stepOld : ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ c, SameOrbit M.move {0, 1} c (mv i c) := by
    intro i hi c
    by_cases hi0 : i = 0
    · subst hi0
      rw [hm0]
      by_cases c1 : c = x
      · rw [c1, e1]; exact hf1
      by_cases c2 : c = y
      · rw [c2, e2]; exact symmO hf1
      by_cases c3 : c = x0
      · rw [c3, e3]; exact fx0y0
      by_cases c4 : c = y0
      · rw [c4, e4]; exact symmO fx0y0
      by_cases c5 : c = x2
      · rw [c5, e5]; exact hf2
      by_cases c6 : c = y2
      · rw [c6, e6]; exact symmO hf2
      by_cases c7 : c = x02
      · rw [c7, e7]; exact gx02y02
      by_cases c8 : c = y02
      · rw [c8, e8]; exact symmO gx02y02
      rw [eo c c1 c2 c3 c4 c5 c6 c7 c8]; exact sameOrbit_single M.move m01 rfl
    · rw [hne i c hi0]; exact sameOrbit_single M.move hi rfl
  have newOld : ∀ c d, SameOrbit mv {0, 1} c d → SameOrbit M.move {0, 1} c d := by
    intro c d h
    refine rtg_lift (fun c d hcd => ?_) h
    obtain ⟨i, hi, rfl⟩ := hcd
    exact stepOld i hi c
  have hinv1 : ∀ c, mv 1 (mv 1 c) = c := fun c => hinv' 1 c
  have key1 : SameOrbit mv {0, 1} x x0 := by
    have r := orbit_key mv {0, 1} 0 1 m01 m11 s (M.move 0) (inv 0) (M.noFixedPoint 0) (hs 0)
      hinv1 (fun c => by rw [h1]; exact M.noFixedPoint 1 c) (fun c => by rw [h1]; exact hs 1 c)
      x y hxy hcol (by rw [hm0]; exact e1) (by rw [hm0, hy0, hx0]; exact e4)
      (fun c hc n1 n2 n3 n4 => by
        have hc' := newOld _ _ hc
        rw [hx0] at n3; rw [hy0] at n4
        rw [hm0]
        exact eo c n1 n2 n3 n4 (fun h => sep _ _ hc' refl2 h) (fun h => sep _ _ hc' hf2 h)
          (fun h => sep _ _ hc' gx02 h) (fun h => sep _ _ hc' gy02 h))
    rwa [hx0] at r
  have key2 : SameOrbit mv {0, 1} x2 x02 := by
    have r := orbit_key mv {0, 1} 0 1 m01 m11 s (M.move 0) (inv 0) (M.noFixedPoint 0) (hs 0)
      hinv1 (fun c => by rw [h1]; exact M.noFixedPoint 1 c) (fun c => by rw [h1]; exact hs 1 c)
      x2 y2 d45 cx2y2 (by rw [hm0]; exact e5) (by rw [hm0, hy02, hx02]; exact e8)
      (fun c hc n1 n2 n3 n4 => by
        have hc' := newOld _ _ hc
        rw [hx02] at n3; rw [hy02] at n4
        rw [hm0]
        exact eo c (fun h => sep _ _ refl0 hc' h.symm) (fun h => sep _ _ hf1 hc' h.symm)
          (fun h => sep _ _ fx0 hc' h.symm) (fun h => sep _ _ fy0 hc' h.symm) n1 n2 n3 n4)
    rwa [hx02] at r
  have symmN : ∀ {p q}, SameOrbit mv {0, 1} p q → SameOrbit mv {0, 1} q p :=
    fun h => sameOrbit_symm mv hinv' _ h
  have n0 : ∀ {p q}, m p = q → SameOrbit mv {0, 1} p q :=
    fun h => sameOrbit_single mv m01 (by rw [hm0]; exact h)
  have stepNew : ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ c, SameOrbit mv {0, 1} c (M.move i c) := by
    intro i hi c
    by_cases hi0 : i = 0
    · subst hi0
      by_cases c1 : c = x
      · rw [c1, hx0]; exact key1
      by_cases c2 : c = y
      · rw [c2, hy0]; exact ((n0 e2).trans key1).trans (n0 e3)
      by_cases c3 : c = x0
      · rw [c3, rx0]; exact symmN key1
      by_cases c4 : c = y0
      · rw [c4, ry0]; exact ((n0 e4).trans (symmN key1)).trans (n0 e1)
      by_cases c5 : c = x2
      · rw [c5, hx02]; exact key2
      by_cases c6 : c = y2
      · rw [c6, hy02]; exact ((n0 e6).trans key2).trans (n0 e7)
      by_cases c7 : c = x02
      · rw [c7, rx02]; exact symmN key2
      by_cases c8 : c = y02
      · rw [c8, ry02]; exact ((n0 e8).trans (symmN key2)).trans (n0 e5)
      exact n0 (eo c c1 c2 c3 c4 c5 c6 c7 c8)
    · rw [← hne i c hi0]; exact sameOrbit_single mv hi rfl
  have hconn' : ∀ c d, SameOrbit mv Finset.univ c d := by
    intro c d
    refine rtg_lift (fun c d hcd => ?_) (M.connected c d)
    obtain ⟨i, -, rfl⟩ := hcd
    by_cases hi0 : i = 0
    · subst hi0
      exact sameOrbit_mono mv (Finset.subset_univ _) (stepNew 0 m01 c)
    · rw [← hne i c hi0]; exact sameOrbit_single mv (Finset.mem_univ _) rfl
  let M' : FlagMap e := ⟨mv, hinv', hnfp', hcomm', hfour', hconn'⟩
  refine ⟨M', ?_, ?_, ?_⟩
  · intro c d
    show SameOrbit mv {1, 2} c d ↔ SameOrbit M.move {1, 2} c d
    have nz : ∀ i ∈ ({1, 2} : Finset (Fin 3)), i ≠ 0 := by decide
    constructor
    · intro h
      refine rtg_lift (fun c d hcd => ?_) h
      obtain ⟨i, hi, rfl⟩ := hcd
      rw [hne i c (nz i hi)]; exact sameOrbit_single M.move hi rfl
    · intro h
      refine rtg_lift (fun c d hcd => ?_) h
      obtain ⟨i, hi, rfl⟩ := hcd
      rw [← hne i c (nz i hi)]; exact sameOrbit_single mv hi rfl
  · intro c d
    show SameOrbit mv {0, 1} c d ↔ SameOrbit M.move {0, 1} c d
    constructor
    · exact newOld c d
    · intro h
      refine rtg_lift (fun c d hcd => ?_) h
      obtain ⟨i, hi, rfl⟩ := hcd
      exact stepNew i hi c
  · refine not_orientable_of_cut M M' s hs
      (fun i c => i = 0 ∧ (c = x ∨ c = x0 ∨ c = x2 ∨ c = x02 ∨ c = y ∨ c = y0 ∨ c = y2 ∨
        c = y02)) (fun i c hB => ?_) hcut 0 (by show mv 0 x = y; rw [hm0]; exact e1) hcol
    show mv i c = M.move i c
    by_cases hi : i = 0
    · subst hi
      have hc : ¬ (c = x ∨ c = x0 ∨ c = x2 ∨ c = x02 ∨ c = y ∨ c = y0 ∨ c = y2 ∨ c = y02) :=
        fun h => hB ⟨rfl, h⟩
      simp only [not_or] at hc
      obtain ⟨c1, c3, c5, c7, c2, c4, c6, c8⟩ := hc
      rw [hm0]; exact eo c c1 c2 c3 c4 c5 c6 c7 c8
    · exact hne i c hi

theorem transfer {e n m : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ} (M M' : FlagMap e)
    (hM : HasDegrees M d t)
    (hv : ∀ a b, SameOrbit M'.move {1, 2} a b ↔ SameOrbit M.move {1, 2} a b)
    (hf : ∀ a b, SameOrbit M'.move {0, 1} a b ↔ SameOrbit M.move {0, 1} a b) :
    HasDegrees M' d t := by
  obtain ⟨vertex, face, hvx, hfx, hvc, hfc⟩ := hM
  exact ⟨vertex, face, fun a b => (hvx a b).trans (hv a b).symm,
    fun a b => (hfx a b).trans (hf a b).symm, hvc, hfc⟩

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_R1_H2_R1.H2 := by
  intro h1 h2 e n m hn hm d t hd ht hsd hst hc M hM horient hsf hbr
  obtain ⟨s, hs⟩ := horient
  by_cases hcs : ∃ a b, a ≠ b ∧ s a = s b ∧ SameOrbit M.move {1, 2} a b ∧
      SameOrbit M.move {0, 1} a b ∧ Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
              ¬ (i = 1 ∧ (c = a ∨ c = M.move 1 a ∨ c = b ∨ c = M.move 1 b))) a b
  · obtain ⟨a, b, hab, hcol, hv, hf, hcut⟩ := hcs
    obtain ⟨M', hv', hf', hno⟩ := cornerSwap M s hs a b hab hcol hv hf hcut
    exact ⟨M', transfer M M' hM hv' hf', hno⟩
  by_cases hes : ∃ x y, x ≠ y ∧ s x = s y ∧ SameOrbit M.move {0, 1} x y ∧
      ¬ SameOrbit M.move {0, 1} x (M.move 2 x) ∧
      SameOrbit M.move {0, 1} (M.move 2 x) (M.move 2 y) ∧
      Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
              ¬ (i = 0 ∧ (c = x ∨ c = M.move 0 x ∨ c = M.move 2 x ∨ c = M.move 0 (M.move 2 x) ∨
                c = y ∨ c = M.move 0 y ∨ c = M.move 2 y ∨ c = M.move 0 (M.move 2 y)))) x y
  · obtain ⟨x, y, hxy, hcol, hf1, hdf, hf2, hcut⟩ := hes
    obtain ⟨M', hv', hf', hno⟩ := edgeSwap M s hs x y hxy hcol hf1 hf2 hdf hcut
    exact ⟨M', transfer M M' hM hv' hf', hno⟩
  have hc' : ∀ a b, a ≠ b → s a = s b → SameOrbit M.move {1, 2} a b →
      SameOrbit M.move {0, 1} a b → ¬ Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
              ¬ (i = 1 ∧ (c = a ∨ c = M.move 1 a ∨ c = b ∨ c = M.move 1 b))) a b :=
    fun a b hab hcol hv hf hcut => hcs ⟨a, b, hab, hcol, hv, hf, hcut⟩
  by_cases hp : ∃ x y, x ≠ y ∧ s x = s y ∧ SameOrbit M.move {0, 1} x y ∧
      ¬ SameOrbit M.move {0, 1} x (M.move 2 x) ∧ SameOrbit M.move {0, 1} (M.move 2 x) (M.move 2 y)
  · exact h2 e n m hn hm d t hd ht hsd hst hc M s hM hs hsf hbr hp hc'
      (fun x y hxy hcol hf1 hdf hf2 hcut => hes ⟨x, y, hxy, hcol, hf1, hdf, hf2, hcut⟩)
  · exact h1 e n m hn hm d t hd ht hsd hst hc M s hM hs hsf hbr hc'
      (fun x y hxy hcol hf1 hdf hf2 => hp ⟨x, y, hxy, hcol, hf1, hdf, hf2⟩)

end OMA.R_arxiv_2008_00573_R1_H2_R1_H2_R1
