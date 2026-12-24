import OMAStatements.S_mo_349647
import Mathlib

namespace OMA.S_mo_349647

/-!
An all-orders listing argument building on @thematthewdunlop-cpu's
desk note 523317 about signed permutations and Gram matrices.
For related permutation group results see Neumann and Vaughan-Lee,
An essay on BFC groups, Lemma 3.1, and Xia and Zheng, arXiv:2608.25792,
Theorem 3.2. We use a direct translate-averaging proof to obtain a
slightly longer sequence with a specific row-by-row decoding order.
-/


section
open scoped InnerProductSpace
open Set
open Submodule
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-264528.lean#L125-L152 (via LTS Wiki)
private theorem gram_isometry [FiniteDimensional ℝ E] {ι : Type} [DecidableEq ι]
    (I : Finset ι) (a b : ι → E)
    (h : ∀ i ∈ I, ∀ j ∈ I, ⟪a i, a j⟫_ℝ = ⟪b i, b j⟫_ℝ) :
    ∃ e : E ≃ₗᵢ[ℝ] E, ∀ i ∈ I, e (a i) = b i := by
  induction I using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ E, by simp⟩
  | @insert k I hk ih =>
    obtain ⟨e, he⟩ := ih (fun i hi j hj => h i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj))
    have hn : ‖e (a k)‖ = ‖b k‖ := by
      have hi := (e.inner_map_map (a k) (a k)).trans
        (h k (Finset.mem_insert_self _ _) k (Finset.mem_insert_self _ _))
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
      nlinarith [norm_nonneg (e (a k)), norm_nonneg (b k)]
    let r := (ℝ ∙ (e (a k) - b k))ᗮ.reflection
    refine ⟨e.trans r, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with (rfl | hi)
    · exact Submodule.reflection_sub hn
    · change r (e (a i)) = b i
      rw [he i hi]
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right]
      have hij := (e.inner_map_map (a i) (a k)).trans
        (h i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_self _ _))
      rw [he i hi] at hij
      exact sub_eq_zero.mpr hij

/-- Equal Gram matrices are realized by an isometry of the whole space.
At each step a reflection aligns one more vector while fixing the earlier ones. -/
theorem geom {n : ℕ} {ι : Type} [Fintype ι] {x y : Fin n → EuclideanSpace ℝ ι}
    (h : ∀ i j, ⟪x i, x j⟫_ℝ = ⟪y i, y j⟫_ℝ) :
    ∃ e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι, ∀ i, e (x i) = y i := by
  obtain ⟨e, he⟩ := gram_isometry Finset.univ x y (fun i _ j _ => h i j)
  exact ⟨e, fun i => he i (Finset.mem_univ _)⟩

end

open scoped RealInnerProductSpace


/-- Switching representatives of lines multiplies their mutual inner
product by the product of the corresponding signs. -/
theorem move_iff {n : ℕ} {ι : Type} [Fintype ι] {a b : ℝ} (ha : 0 < a)
    {x y : Fin n → E ι} {P Q : Pattern n} (hP : Valid P) (hQ : Valid Q)
    (hx : Gram x P a b) (hy : Gram y Q a b) (g : Signed n) :
    Move P Q g ↔ Congruent x y g := by
  let z : Fin n → E ι := fun i => sign (g.2 i) • y (g.1 i)
  have entry (i j : Fin n) :
      Q (g.1 i) (g.1 j) = (P i j ^^ g.2 i ^^ g.2 j) ↔
      ⟪x i, x j⟫ = ⟪z i, z j⟫ := by
    dsimp only [z]
    rw [hx, real_inner_smul_left, real_inner_smul_right, hy]
    simp only [g.1.injective.eq_iff]
    by_cases hij : i = j
    · subst j
      cases h : g.2 i <;> simp [sign, hP.1, hQ.1]
    rw [if_neg hij, if_neg hij]
    have hne : a ≠ -a := by linarith
    cases g.2 i <;> cases g.2 j <;> cases P i j <;> cases Q (g.1 i) (g.1 j) <;>
      simp [sign, hne, Ne.symm hne]
  constructor
  · exact fun h => geom (x := x) (y := z) fun i j => (entry i j).mp (h i j)
  rintro ⟨e, he⟩ i j
  apply (entry i j).mpr
  rw [← e.inner_map_map, he i, he j]


/-- Place each unordered pair of indices in its own coordinate. -/
theorem realize {n : ℕ} (P : Pattern n) (hP : Valid P) :
    ∃ x : Fin n → EuclideanSpace ℝ (Fin n × Fin n), ∀ i j,
      ⟪x i, x j⟫ = if i = j then (n : ℝ) else sign (P i j) := by
  let e (i j : Fin n) := (min i j, max i j)
  let a (i j : Fin n) : ℝ := if i ≤ j then 1 else sign (P i j)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/reductions/Erdos864.erdos_864.R3.lean#L64-L75 (via LTS Wiki)
  -- Adapted to finite indices and equality of coordinate pairs.
  have he {i₁ i₂ j₁ j₂ : Fin n} (h : e i₁ i₂ = e j₁ j₂) :
      (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁) := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rcases le_total i₁ i₂ with hi | hi <;> rcases le_total j₁ j₂ with hj | hj
    · simp only [min_eq_left hi, max_eq_right hi, min_eq_left hj, max_eq_right hj] at h1 h2
      exact Or.inl ⟨h1, h2⟩
    · simp only [min_eq_left hi, max_eq_right hi, min_eq_right hj, max_eq_left hj] at h1 h2
      exact Or.inr ⟨h1, h2⟩
    · simp only [min_eq_right hi, max_eq_left hi, min_eq_left hj, max_eq_right hj] at h1 h2
      exact Or.inr ⟨h2, h1⟩
    · simp only [min_eq_right hi, max_eq_left hi, min_eq_right hj, max_eq_left hj] at h1 h2
      exact Or.inl ⟨h2, h1⟩
  refine ⟨fun i => ∑ k, EuclideanSpace.single (e i k) (a i k), ?_⟩
  intro i j
  rw [sum_inner]
  simp only [inner_sum, EuclideanSpace.inner_single_left, PiLp.single_apply,
    conj_trivial]
  split_ifs with hij
  · subst j
    conv_rhs => rw [show (n : ℝ) = ∑ _k : Fin n, (1 : ℝ) by simp]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl]
      unfold a sign
      split_ifs <;> norm_num
    · intro l _ hl
      rw [if_neg (show e i k ≠ e i l from fun h => by rcases he h with h | h <;> grind),
        mul_zero]
    · simp
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · rw [if_pos (show e i j = e j i by simp only [e, min_comm i j, max_comm i j])]
        rcases lt_or_gt_of_ne hij with h | h
        · simp [a, h.le, h.not_ge, hP.2 j i]
        · simp [a, h.le, h.not_ge]
      · intro l _ hl
        rw [if_neg (show e i j ≠ e j l from fun h => by rcases he h with h | h <;> grind),
          mul_zero]
      · simp
    · intro k _ hk
      apply Finset.sum_eq_zero
      intro l _
      rw [if_neg (show e i k ≠ e j l from fun h => by rcases he h with h | h <;> grind),
        mul_zero]
    · simp


open SimpleGraph in
/-- A pattern is a binary labeling of the complete graph. Choosing a representative
and a signed permutation sending the pattern to it gives an injective encoding. -/
theorem lower {n : ℕ} (L : Finset (Pattern n))
    (hL : ∀ P : Pattern n, Valid P → ∃ Q ∈ L, ∃ g : Signed n, Move P Q g) :
    2 ^ (n.choose 2) ≤ L.card * (n.factorial * 2^n) := by
  classical
  let P (C : TopEdgeLabeling (Fin n) Bool) : Pattern n := fun i j =>
    if h : (⊤ : SimpleGraph (Fin n)).Adj i j then C.get i j h else false
  have encode (C : TopEdgeLabeling (Fin n) Bool) :
      ∃ p : ↥L × Signed n, Move (P C) p.1 p.2 := by
    have hv : Valid (P C) := by
      refine ⟨fun i => by simp [P], ?_⟩
      intro i j
      by_cases h : (⊤ : SimpleGraph (Fin n)).Adj i j
      · simp only [P, dif_pos h, dif_pos h.symm]
        exact EdgeLabeling.get_comm _ _ _
      · have e : i = j := by simpa using h
        rw [e]
    obtain ⟨Q, hQ, g, hg⟩ := hL _ hv
    exact ⟨(⟨Q, hQ⟩, g), hg⟩
  choose f hf using encode
  have hi : Function.Injective f := by
    intro C D e
    apply EdgeLabeling.ext_get
    intro i j hij
    have h := hf C i j
    rw [e] at h
    have he := h.symm.trans (hf D i j)
    simpa only [Bool.xor_left_inj, P, dif_pos hij] using he
  simpa only [card_topEdgeLabeling, Fintype.card_bool, Fintype.card_fin, Signed,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_coe] using
    Fintype.card_le_of_injective f hi

/-- Permutations that preserve the pattern up to independent sign changes. -/
def autos {n : ℕ} (P : Pattern n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | ∃ s : Fin n → Bool, Move P P (g,s)}
  one_mem' := by
    refine ⟨fun _ => false, ?_⟩
    intro i j
    simp
  mul_mem' := by
    rintro g h ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨fun i => v i ^^ u (h i), ?_⟩
    intro i j
    change P (g (h i)) (g (h j)) =
      (P i j ^^ (v i ^^ u (h i)) ^^ (v j ^^ u (h j)))
    change ∀ i j, P (g i) (g j) = (P i j ^^ u i ^^ u j) at hu
    change ∀ i j, P (h i) (h j) = (P i j ^^ v i ^^ v j) at hv
    rw [hu, hv]
    simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
  inv_mem' := by
    rintro g ⟨u, hu⟩
    refine ⟨fun i => u (g.symm i), ?_⟩
    intro i j
    change ∀ i j, P (g i) (g j) = (P i j ^^ u i ^^ u j) at hu
    have hh := hu (g.symm i) (g.symm j)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hh
    change P (g.symm i) (g.symm j) = (P i j ^^ u (g.symm i) ^^ u (g.symm j))
    rw [hh]
    cases u (g.symm i) <;> cases u (g.symm j) <;> simp

theorem mem_autos {n : ℕ} {P : Pattern n} {g : Equiv.Perm (Fin n)} :
    g ∈ autos P ↔ ∃ s : Fin n → Bool, Move P P (g,s) := Iff.rfl

/-- Each marked vertex is in the orbit of the seed. Once all vertices
are marked, composing two orbit witnesses gives transitivity. -/
theorem hit_trans {n : ℕ} {P : Pattern n} (z : Fin n) (l : List (Signed n))
    (h : hit z l = Finset.univ) (hv : ∀ g ∈ l, Move P P g) :
    ∀ i j, ∃ g ∈ autos P, g i = j := by
  have reach (t : List (Signed n)) (ht : ∀ g ∈ t, Move P P g) :
      ∀ i ∈ hit z t, ∃ g ∈ autos P, g z = i := by
    induction t with
    | nil =>
      intro i hi
      have hi' : i = z := Finset.mem_singleton.mp hi
      exact ⟨1, (autos P).one_mem, hi'.symm⟩
    | cons d t ih =>
      have hd : d.1 ∈ autos P := mem_autos.mpr ⟨d.2, ht d (by simp)⟩
      have step := ih fun a ha => ht a (List.mem_cons_of_mem _ ha)
      intro i hi
      rcases Finset.mem_union.mp hi with hin | hin
      · exact step _ hin
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hin
      obtain ⟨a,ha,rfl⟩ := step j hj
      exact ⟨d.1 * a, (autos P).mul_mem hd ha, rfl⟩
  intro i j
  obtain ⟨a,ha,rfl⟩ := reach l hv i (by rw [h]; exact Finset.mem_univ _)
  obtain ⟨b,hb,rfl⟩ := reach l hv j (by rw [h]; exact Finset.mem_univ _)
  exact ⟨b * a⁻¹, (autos P).mul_mem hb ((autos P).inv_mem ha), by simp⟩


/-- Averaging a translate of S over a transitive group. Right translation
makes the number of group elements taking i into S independent of i. -/
theorem average {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (hG : ∀ i j : Fin n, ∃ g ∈ G, g i = j) (S : Finset (Fin n)) :
    ∃ g ∈ G, n * (S ∩ S.image g).card ≤ S.card * S.card := by
  classical
  let f (i : Fin n) := if i ∈ S then 1 else (0 : ℕ)
  have hf : ∑ i, f i = S.card := by
    simp [f]
  have uniform (i j : Fin n) : ∑ g : G, f (g.val i) = ∑ g : G, f (g.val j) := by
    obtain ⟨a, ha, rfl⟩ := hG j i
    exact Fintype.sum_equiv (Equiv.mulRight (⟨a,ha⟩ : G)) _ _ (fun _ => rfl)
  have point_count (i : Fin n) : n * ∑ g : G, f (g.val i) = Fintype.card G * S.card := by
    calc
      _ = ∑ _j : Fin n, ∑ g : G, f (g.val i) := by simp
      _ = ∑ j : Fin n, ∑ g : G, f (g.val j) :=
        Finset.sum_congr rfl fun j _ => uniform i j
      _ = ∑ _g : G, S.card := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g _ => (Equiv.sum_comp g.val f).trans hf
      _ = _ := by simp
  have hcnt (g : G) : (S ∩ S.image g.val).card = ∑ i ∈ S, f (g.val i) := by
    rw [← Finset.sum_image (f := f) g.val.injective.injOn]
    simp only [f, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext x
    simp [and_comm]
  have hsum : ∑ g : G, n * (S ∩ S.image g.val).card =
      ∑ _g : G, S.card * S.card := by
    simp_rw [hcnt]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    simp_rw [point_count]
    simp [mul_comm, mul_assoc]
  by_contra! h
  exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun g _ => h g.val g.property)).ne hsum.symm

/-- Before half coverage the set at least doubles every two steps.
After half coverage its complement at least halves at every step. -/
theorem expansion {n k : ℕ} (hn : n ≤ 2^k) (f : ℕ → ℕ) (hf : f 0 = 1)
    (hm : Monotone f) (hb : ∀ i, f i ≤ n)
    (hg : ∀ i, 2 * n * f i ≤ n * f (i + 1) + f i * f i) :
    f (3*k) = n := by
  have hp : 0 < n := by have := hb 0; omega
  have hhalf : n ≤ 2 * f (2*k) := by
    by_contra! h
    have grow (i : ℕ) (hi : i ≤ 2*k) : 3 * f i ≤ 2 * f (i+1) := by
      have hsmall : 2 * f i ≤ n := by have := hm hi; omega
      apply Nat.le_of_mul_le_mul_left _ hp
      linarith only [hg i, Nat.mul_le_mul_right (f i) hsmall]
    have hd (i : ℕ) (hi : i ≤ k) : 2^i ≤ f (2*i) := by
      induction i with
      | zero => simp [hf]
      | succ i ih =>
        have h₀ := ih (by omega)
        have h₁ := grow (2*i) (by omega)
        have h₂ := grow (2*i+1) (by omega)
        rw [pow_succ, show 2 * (i+1) = 2*i+1+1 by omega]
        omega
    have := hd k le_rfl
    omega
  have shrink (i : ℕ) (hi : 2*k ≤ i) :
      2 * (n - f (i+1)) ≤ n - f i := by
    have hl : n ≤ 2 * f i := hhalf.trans (Nat.mul_le_mul_left _ (hm hi))
    have hstep : n + f i ≤ 2 * f (i+1) := by
      apply Nat.le_of_mul_le_mul_left _ hp
      nlinarith only [hg i, hl, hb i]
    omega
  have decay (i : ℕ) : 2^i * (n - f (2*k+i)) < n := by
    induction i with
    | zero =>
      rw [pow_zero, one_mul, Nat.add_zero]
      have := hm (Nat.zero_le (2*k))
      omega
    | succ i ih =>
      rw [pow_succ, mul_assoc, ← Nat.add_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (shrink (2*k+i) (by omega))) ih
  rw [show 3*k = 2*k+k by omega]
  have hlt := lt_of_lt_of_le (decay k) hn
  have he := hb (2*k+k)
  by_contra h
  have hpos : 1 ≤ n - f (2*k+k) := by omega
  exact hlt.not_ge (by simpa using Nat.mul_le_mul_left (2^k) hpos)

theorem listed_bound {n : ℕ} (z : Fin n) (k : ℕ) :
    (listed z k).card ≤ 2^n * (n.factorial * 2^n)^(3*k) := by
  classical
  unfold listed
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  simp [Code, Signed, Fintype.card_perm]

/-- If a sequence of moves preserves the pattern, the rows reached by
the sequence are determined by the starting row. -/
theorem rows_correct {n : ℕ} (z : Fin n) (P : Pattern n) (l : List (Signed n))
    (hv : ∀ g ∈ l, Move P P g) :
    ∀ i ∈ hit z l, ∀ j, decode z (P z) l i j = P i j := by
  induction l with
  | nil => simp [hit, decode]
  | cons g l ih =>
    have hg := hv g (List.mem_cons_self ..)
    have ih' := ih (fun a ha => hv a (List.mem_cons_of_mem _ ha))
    intro i hi j
    simp only [decode]
    split
    · next h => exact ih' i h j
    · next h =>
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hi).resolve_left h)
      rw [Equiv.symm_apply_apply, ih' _ hu]
      simpa using (hg u (g.1.symm j)).symm

/-- Successively double the amount of information up to constant factors
by selecting a translate with overlap no larger than the mean. -/
theorem covering {n k : ℕ} (z : Fin n) (P : Pattern n) (hk : n ≤ 2^k)
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : ∀ i j : Fin n, ∃ g ∈ G, g i = j)
    (hs : ∀ g ∈ G, ∃ s, Move P P (g,s)) :
    ∃ l : List (Signed n), l.length = 3*k ∧ hit z l = Finset.univ ∧ ∀ g ∈ l, Move P P g := by
  classical
  have step (s : Finset (Fin n)) :
      ∃ g : Signed n, Move P P g ∧
        2*n*s.card ≤ n*(s ∪ s.image g.1).card + s.card*s.card := by
    obtain ⟨g,hg,hov⟩ := average G hG s
    obtain ⟨t,ht⟩ := hs g hg
    refine ⟨(g,t),ht,?_⟩
    have he := Finset.card_union_add_card_inter s (s.image g)
    rw [Finset.card_image_of_injective s g.injective] at he
    dsimp only
    nlinarith
  choose next hn hd using step
  let L : ℕ → List (Signed n) := Nat.rec [] (fun _ l => next (hit z l) :: l)
  have hl (i : ℕ) : (L i).length = i ∧ ∀ g ∈ L i, Move P P g := by
    induction i with
    | zero => simp [L]
    | succ i ih =>
      change (next (hit z (L i)) :: L i).length = _ ∧ _
      refine ⟨by rw [List.length_cons, ih.1], fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl | h
      · apply hn
      · exact ih.2 _ h
  let f := fun i => (hit z (L i)).card
  have hm : Monotone f := monotone_nat_of_le_succ fun _ =>
    Finset.card_le_card Finset.subset_union_left
  have hfin := expansion hk f (by simp [f,L,hit]) hm
    (fun i => by simpa using (Finset.card_le_univ (hit z (L i)))) (fun i => hd (hit z (L i)))
  refine ⟨L (3*k), (hl _).1, ?_, (hl _).2⟩
  apply Finset.eq_univ_of_card
  simpa using hfin

theorem list_complete {n k : ℕ} (z : Fin n) (P : Pattern n) (hP : Valid P)
    (l : List (Signed n)) (hl : l.length = 3*k) (hall : hit z l = Finset.univ)
    (hv : ∀ g ∈ l, Move P P g) :
    P ∈ listed z k := by
  classical
  have eq : decode z (P z) l = P := by
    funext i j
    exact rows_correct z P l hv i (by simp [hall]) j
  obtain ⟨v, rfl⟩ : ∃ v : Fin (3*k) → Signed n, List.ofFn v = l := by
    rw [← hl]
    exact ⟨l.get, List.ofFn_get _⟩
  exact Finset.mem_image.mpr ⟨(P z,v), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hall, by simpa [output, eq] using hP, by simpa [output, eq] using hv⟩, eq⟩

theorem listed_iff {n k : ℕ} (z : Fin n) (hk : n ≤ 2^k)
    {ι : Type} [Fintype ι] {a b : ℝ} (ha : 0 < a) {x : Fin n → E ι}
    {P : Pattern n} (hP : Valid P) (hx : Gram x P a b) :
    P ∈ listed z k ↔ SymmetricLines x := by
  classical
  have hm := move_iff ha hP hP hx hx
  constructor
  · intro h i j
    obtain ⟨c,hc,he⟩ := Finset.mem_image.mp h
    have hc' : Accept z c := (Finset.mem_filter.mp hc).2
    obtain ⟨g,hg,hij⟩ := hit_trans z _ hc'.1 hc'.2.2 i j
    obtain ⟨s,hs⟩ := mem_autos.mp hg
    rw [he] at hs
    exact ⟨(g,s), hij, (hm _).mp hs⟩
  · intro h
    have ht (i j : Fin n) : ∃ g ∈ autos P, g i = j := by
      obtain ⟨g,hij,hg⟩ := h i j
      exact ⟨g.1, mem_autos.mpr ⟨g.2,(hm g).mpr hg⟩, hij⟩
    obtain ⟨l,hl,hall,hv⟩ := covering z P hk (autos P) ht (fun _ h => mem_autos.mp h)
    exact list_complete z P hP l hl hall hv

end OMA.S_mo_349647

open OMA.S_mo_349647 in
theorem OMA.solution : type_of% @OMA.S_mo_349647.main := by
  intro n k _ hk z
  refine ⟨listed_bound z k, ?_, ?_⟩
  · intro ι _ a b ha _ x y P Q hP hQ hx hy
    exact ⟨listed_iff z hk ha hP hx, move_iff ha hP hQ hx hy⟩
  · intro L hL
    apply lower L
    intro P hP
    obtain ⟨x,hx⟩ := realize P hP
    exact hL P hP ⟨x, by simpa [Gram, E] using hx⟩

