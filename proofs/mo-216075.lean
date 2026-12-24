import OMAStatements.S_mo_216075

/-!
# Adjunctions of uniformly locally connected spaces: a counterexample

Source: [MathOverflow 216075](https://mathoverflow.net/questions/216075).

Let `V` be the real vector space with basis `y_j`, `e_{j,l}` (`j` a finite sequence of naturals, `l : ℕ`). A function
`g` is coded by an infinite sequence of naturals; the functional `Λ_g` sees only the indices `j` that are initial
segments of this sequence, with coefficient `1` at `y_j` and `g (j, l) + 1` at `e_{j,l}`. Give `V` the weakest topology
for which all coordinates and all `Λ_g` are continuous.

We take `X = V × [0, 1]`, glue its bottom `V × {0}` to a point, and call the result `Z` (the cone over `V` with the
quotient topology).

* The hypotheses: `X` is uniformly locally connected by straight segments, and `X × X` and `Z × Z` are regular
  continuous images of second countable spaces, hence perfectly normal.
* The conclusion fails. Suppose a homotopy `H` as in the definition is given, and write
  `b_{j,l} = y_j - e_{j,l} / (g (j, l) + 1)`.
  1. Choose each `g (j, l)` separately, such that the path of `H` from `(b_{j,l}, 1 / (l + 1))` to `(y_j, 1 / (l + 1))`
     stays at positive height and the vector components of its points satisfy finitely many prescribed coordinate
     bounds around `y_j`.
  2. Let `j` be an initial segment of the sequence of `g`. Then `Λ_g b_{j,l} = 0` and `Λ_g y_j = 1`, so the path passes
     a point whose vector component has `Λ_g = 1 / 2`.
  3. By the coordinate bounds, the chosen points form a closed set. It misses the apex, so its complement is a
     neighbourhood of the apex.
  4. By continuity of `H` there is a neighbourhood `N` of the apex such that all paths between points of `N` avoid this
     closed set. The vectors `b_{j,l}` tend to `0` along the initial segments `j` of `g`, uniformly in `l`. So we can
     first choose `j` and then `l` large enough to put both endpoints in `N`, which is a contradiction.
-/

/-!
Core of the disproof: the cone (with the quotient topology) over a suitable
countable-dimensional weak-topology vector space is not uniformly locally connected.
-/

open Topology Filter Set unitInterval

namespace GluingCounterexample

/-- index set: `inl j` is the vector `y_j`, `inr (j, l)` is the vector `e_{j,l}` -/
abbrev J := List ℕ
abbrev Idx := J ⊕ (J × ℕ)
abbrev Gam := J × ℕ → ℕ

/-- the initial segment of length `n` of the code of `g` -/
def seg (g : Gam) (n : ℕ) : J := (List.range n).map fun k => g (Denumerable.ofNat (J × ℕ) k)

lemma seg_length (g : Gam) (n : ℕ) : (seg g n).length = n := by simp [seg]

lemma seg_inj (g : Gam) : Function.Injective (seg g) := fun a b h => by
  have := congrArg List.length h
  simpa [seg_length] using this

lemma seg_almost_disjoint {g h : Gam} (hgh : g ≠ h) :
    ∃ N, ∀ n ≥ N, seg g n ∉ range (seg h) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hgh
  refine ⟨Encodable.encode x + 1, ?_⟩
  rintro n hn ⟨m, hm⟩
  have hmn : m = n := by
    have := congrArg List.length hm
    simpa [seg_length] using this
  subst hmn
  apply hx
  have h1 := List.map_inj_left.mp hm (Encodable.encode x) (List.mem_range.mpr (by omega))
  rw [Denumerable.ofNat_encode] at h1
  exact h1.symm

open Classical in
/-- coefficients of the functional `Λ_g` -/
noncomputable def coef (g : Gam) : Idx → ℝ
  | .inl j => if j ∈ range (seg g) then 1 else 0
  | .inr (j, l) => if j ∈ range (seg g) then (g (j, l) : ℝ) + 1 else 0

/-- the vector space -/
def V : Type := Idx →₀ ℝ

noncomputable instance : AddCommGroup V := inferInstanceAs (AddCommGroup (Idx →₀ ℝ))
noncomputable instance : Module ℝ V := inferInstanceAs (Module ℝ (Idx →₀ ℝ))

/-- coordinate functionals -/
noncomputable def crd (i : Idx) : V →ₗ[ℝ] ℝ := Finsupp.lapply (R := ℝ) i

/-- the functionals `Λ_g` -/
noncomputable def lam (g : Gam) : V →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (coef g)

/-- all functionals together -/
noncomputable def Phi : V →ₗ[ℝ] (Idx ⊕ Gam → ℝ) :=
  LinearMap.pi fun k => Sum.elim crd lam k

noncomputable instance : TopologicalSpace V := TopologicalSpace.induced Phi inferInstance

lemma Phi_inducing : IsInducing Phi := ⟨rfl⟩

lemma Phi_inj : Function.Injective Phi := fun a b h => by
  refine Finsupp.ext fun i => ?_
  exact congrFun h (Sum.inl i)

lemma Phi_emb : IsEmbedding Phi := ⟨Phi_inducing, Phi_inj⟩

instance : T3Space V := Phi_emb.t3Space
instance : IsTopologicalAddGroup V := topologicalAddGroup_induced Phi
instance : ContinuousSMul ℝ V := continuousSMul_induced Phi

lemma crd_cont (i : Idx) : Continuous (crd i) :=
  (continuous_apply (Sum.inl i : Idx ⊕ Gam)).comp Phi_inducing.continuous

lemma lam_cont (g : Gam) : Continuous (lam g) :=
  (continuous_apply (Sum.inr g : Idx ⊕ Gam)).comp Phi_inducing.continuous

/-- basis vectors -/
noncomputable def bas (i : Idx) : V := Finsupp.single i (1 : ℝ)

open Classical in
lemma crd_bas (i k : Idx) : crd i (bas k) = if k = i then 1 else 0 := by
  change (Finsupp.single k (1 : ℝ)) i = _
  rw [Finsupp.single_apply]

lemma lam_bas (g : Gam) (k : Idx) : lam g (bas k) = coef g k := by
  change Finsupp.linearCombination ℝ (coef g) (Finsupp.single k (1 : ℝ)) = _
  simp

noncomputable def yy (j : J) : V := bas (.inl j)

/-- the vectors `b = y_j - e_{j,l} / (m+1)` -/
noncomputable def bb (j : J) (l m : ℕ) : V := yy j - ((1 : ℝ) / (m + 1)) • bas (.inr (j, l))

lemma lam_yy (g : Gam) (n : ℕ) : lam g (yy (seg g n)) = 1 := by
  simp [yy, lam_bas, coef]

lemma lam_bb (g : Gam) (n l : ℕ) : lam g (bb (seg g n) l (g (seg g n, l))) = 0 := by
  have h : ((g (seg g n, l) : ℝ) + 1) ≠ 0 := by positivity
  rw [bb, map_sub, map_smul, lam_yy, lam_bas]
  simp only [coef, mem_range_self, if_true, smul_eq_mul]
  field_simp
  ring

lemma bb_tendsto (j : J) (l : ℕ) : Tendsto (fun m => bb j l m) atTop (𝓝 (yy j)) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (bas (.inr (j, l)) : V)
  have h2 := (tendsto_const_nhds (x := yy j)).sub h
  simpa [bb] using h2

/-- the vectors `b` along the branch of `g` tend to `0`, uniformly in `l` -/
lemma bb_branch (g : Gam) :
    Tendsto (fun k : ℕ × ℕ => bb (seg g k.1) k.2 (g (seg g k.1, k.2)))
      (comap Prod.fst atTop) (𝓝 0) := by
  rw [Phi_inducing.tendsto_nhds_iff, tendsto_pi_nhds, map_zero]
  have key : ∀ (φ : V → ℝ), (∃ N, ∀ n ≥ N, ∀ l, φ (bb (seg g n) l (g (seg g n, l))) = 0) →
      Tendsto (fun k : ℕ × ℕ => φ (bb (seg g k.1) k.2 (g (seg g k.1, k.2))))
        (comap Prod.fst atTop) (𝓝 0) := by
    rintro φ ⟨N, hN⟩
    refine tendsto_const_nhds.congr' ?_
    have : ∀ᶠ k : ℕ × ℕ in comap Prod.fst atTop, N ≤ k.1 :=
      tendsto_comap.eventually (eventually_ge_atTop N)
    filter_upwards [this] with k hk
    exact (hN k.1 hk k.2).symm
  rintro (i | h)
  · refine key (crd i) ?_
    have : ∃ j0 : J, ∀ j ≠ j0, ∀ l m, crd i (bb j l m) = 0 := by
      rcases i with j0 | ⟨j0, l0⟩
      · refine ⟨j0, fun j hj l m => ?_⟩
        simp [bb, yy, crd_bas, hj]
      · refine ⟨j0, fun j hj l m => ?_⟩
        simp [bb, yy, crd_bas, hj]
    obtain ⟨j0, hj0⟩ := this
    refine ⟨j0.length + 1, fun n hn l => hj0 _ ?_ _ _⟩
    intro h
    have := congrArg List.length h
    rw [seg_length] at this
    omega
  · refine key (lam h) ?_
    by_cases hgh : g = h
    · subst hgh
      exact ⟨0, fun n _ l => lam_bb g n l⟩
    · obtain ⟨N, hN⟩ := seg_almost_disjoint hgh
      refine ⟨N, fun n hn l => ?_⟩
      have := hN n hn
      rw [bb, map_sub, map_smul, yy, lam_bas, lam_bas]
      simp only [coef, if_neg this]
      simp

/-- Points with `Λ_g = 1/2` that are coordinatewise close to the `y_j` are locally finite. -/
lemma w_locallyFinite (g : Gam) (w : ℕ × ℕ → V) (hw : ∀ k, lam g (w k) = 1 / 2)
    (hclose : ∀ k, ∀ i : Idx, Encodable.encode i ≤ Encodable.encode k →
      |crd i (w k) - crd i (yy (seg g k.1))| < 1 / ((Encodable.encode k : ℝ) + 1)) :
    LocallyFinite fun k => ({w k} : Set V) := by
  have fin_of : ∀ (v : V) (i : Idx) (r : ℝ), crd i v ≠ r →
      ∃ U ∈ 𝓝 v, {k : ℕ × ℕ | w k ∈ U ∧ crd i (yy (seg g k.1)) = r}.Finite := by
    intro v i r hr
    set d := |crd i v - r| with hd
    have hd0 : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hr)
    refine ⟨{x | |crd i x - crd i v| < d / 2}, ?_, ?_⟩
    · apply IsOpen.mem_nhds
      · exact isOpen_lt (((crd_cont i).sub continuous_const).abs) continuous_const
      · simp [hd0]
    · obtain ⟨M, hM⟩ := exists_nat_gt (2 / d)
      have : {k : ℕ × ℕ | Encodable.encode k ≤ M + Encodable.encode i}.Finite :=
        (Set.finite_Iic (M + Encodable.encode i)).preimage Encodable.encode_injective.injOn
      refine this.subset ?_
      rintro k ⟨hk1, hk2⟩
      by_contra hlt
      simp only [mem_setOf_eq, not_le] at hlt hk1
      have h1 := hclose k i (by omega)
      rw [hk2] at h1
      have hkM : (M : ℝ) < (Encodable.encode k : ℝ) + 1 := by
        have : M < Encodable.encode k + 1 := by omega
        exact_mod_cast this
      have h2 : 1 / ((Encodable.encode k : ℝ) + 1) < d / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        rw [div_lt_iff₀ hd0] at hM
        nlinarith
      have h3 : d ≤ |crd i (w k) - r| + |crd i (w k) - crd i v| := by
        rw [hd]
        have := abs_sub_le (crd i v) (crd i (w k)) r
        rw [abs_sub_comm (crd i v) (crd i (w k))] at this
        linarith
      linarith
  intro v
  by_cases hv : lam g v = 1 / 2
  · have hv0 : v ≠ 0 := by
      rintro rfl
      norm_num at hv
    have : ∃ i, crd i v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv0 (Finsupp.ext hcon)
    obtain ⟨i0, hi0⟩ := this
    obtain ⟨U0, hU0, hf0⟩ := fin_of v i0 0 hi0
    by_cases hj : ∃ n, i0 = Sum.inl (seg g n)
    · obtain ⟨n, rfl⟩ := hj
      have hne : v ≠ yy (seg g n) := by
        rintro rfl
        rw [lam_yy] at hv
        norm_num at hv
      have : ∃ i, crd i v ≠ crd i (yy (seg g n)) := by
        by_contra hcon
        push Not at hcon
        exact hne (Finsupp.ext hcon)
      obtain ⟨i1, hi1⟩ := this
      obtain ⟨U1, hU1, hf1⟩ := fin_of v i1 _ hi1
      refine ⟨U0 ∩ U1, inter_mem hU0 hU1, (hf0.union hf1).subset ?_⟩
      rintro k ⟨x, hx, hxU⟩
      rw [mem_singleton_iff] at hx
      subst hx
      by_cases hkn : k.1 = n
      · right
        exact ⟨hxU.2, by rw [hkn]⟩
      · left
        refine ⟨hxU.1, ?_⟩
        rw [yy, crd_bas, if_neg]
        intro h
        exact hkn (seg_inj g (Sum.inl_injective h))
    · refine ⟨U0, hU0, hf0.subset ?_⟩
      rintro k ⟨x, hx, hxU⟩
      rw [mem_singleton_iff] at hx
      subst hx
      refine ⟨hxU, ?_⟩
      rw [yy, crd_bas, if_neg]
      intro h
      exact hj ⟨k.1, h.symm⟩
  · refine ⟨{x | lam g x ≠ 1 / 2}, ?_, ?_⟩
    · exact (isOpen_ne_fun (lam_cont g) continuous_const).mem_nhds hv
    · convert Set.finite_empty
      ext k
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, hxU⟩
      rw [mem_singleton_iff] at hx
      subst hx
      exact hxU (hw k)

def ULC (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ U : Set (X × X), IsOpen U ∧ (∀ x : X, (x, x) ∈ U) ∧
    ∃ H : C(U × unitInterval, X),
      (∀ p : U, H (p, 0) = p.val.1 ∧ H (p, 1) = p.val.2) ∧
      ∀ p : U, p.val.1 = p.val.2 → ∀ t : unitInterval, H (p, t) = p.val.1

/-- for endpoint pairs close enough to a diagonal point, the paths selected by `H` stay in a given
neighbourhood -/
lemma small_paths {Z : Type*} [TopologicalSpace Z] {W : Set (Z × Z)} (hW : IsOpen W)
    (hdiag : ∀ x, (x, x) ∈ W) (H : C(W × I, Z))
    (hconst : ∀ p : W, p.val.1 = p.val.2 → ∀ t, H (p, t) = p.val.1)
    (p : Z) {O : Set Z} (hO : IsOpen O) (hp : p ∈ O) :
    ∀ᶠ x in 𝓝 (p, p), ∃ hx : x ∈ W, ∀ s, H (⟨x, hx⟩, s) ∈ O := by
  have h1 : IsOpen {x : W | ∀ s, H (x, s) ∈ O} := by
    have := (ContinuousMap.isOpen_setOf_mapsTo (X := I) (Y := Z) isCompact_univ hO).preimage
      H.curry.continuous
    convert this using 1
    ext x
    simp [MapsTo]
  have h2 := hW.isOpenMap_subtype_val _ h1
  refine Filter.mem_of_superset (h2.mem_nhds ⟨⟨(p, p), hdiag p⟩, ?_, rfl⟩) ?_
  · intro s
    rw [hconst _ rfl]
    exact hp
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩

section Cone

variable {Z : Type*} [TopologicalSpace Z] {q : V × I → Z}

/-- a continuous function on `V × I` that vanishes on the bottom descends to the cone -/
lemma descend (hq : IsQuotientMap q)
    (hrel : ∀ a b, q a = q b ↔ a = b ∨ (a.2 = 0 ∧ b.2 = 0))
    (F : V × I → ℝ) (hF : Continuous F) (h0 : ∀ a, a.2 = 0 → F a = 0) :
    ∃ f : Z → ℝ, Continuous f ∧ ∀ a, f (q a) = F a := by
  refine ⟨fun z => F (Function.surjInv hq.surjective z), ?_, ?_⟩
  · rw [hq.continuous_iff]
    convert hF using 1
    funext a
    rcases (hrel _ a).mp (Function.surjInv_eq hq.surjective (q a)) with h | h
    · simp only [Function.comp, h]
    · simp only [Function.comp, h0 _ h.1, h0 _ h.2]
  · intro a
    rcases (hrel _ a).mp (Function.surjInv_eq hq.surjective (q a)) with h | h
    · simp only [h]
    · simp only [h0 _ h.1, h0 _ h.2]

/-- heights `1/(l+1)` -/
noncomputable def ht (l : ℕ) : I := ⟨1 / ((l : ℝ) + 1), by positivity, by
  rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) l]⟩

lemma ht_pos (l : ℕ) : 0 < (ht l : ℝ) := by
  change 0 < 1 / ((l : ℝ) + 1)
  positivity

lemma ht_tendsto : Tendsto ht atTop (𝓝 0) := by
  rw [tendsto_subtype_rng]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem cone_not_ulc (hq : IsQuotientMap q)
    (hrel : ∀ a b, q a = q b ↔ a = b ∨ (a.2 = 0 ∧ b.2 = 0)) : ¬ ULC Z := by
  rintro ⟨W, hW, hdiag, H, hends, hconst⟩
  obtain ⟨h, hh, hhq⟩ := descend hq hrel (fun a => (a.2 : ℝ)) (by fun_prop)
    (fun a ha => by simp [ha])
  have hc : ∀ i : Idx, ∃ f : Z → ℝ, Continuous f ∧ ∀ a, f (q a) = (a.2 : ℝ) * crd i a.1 :=
    fun i => descend hq hrel _
      ((continuous_subtype_val.comp continuous_snd).mul ((crd_cont i).comp continuous_fst))
      (fun a ha => by simp [ha])
  choose c hc hcq using hc
  -- step 1: the choice of `g`
  have step1 : ∀ x : J × ℕ, ∃ m : ℕ, ∃ hx : (q (bb x.1 x.2 m, ht x.2), q (yy x.1, ht x.2)) ∈ W,
      ∀ s, 0 < h (H (⟨_, hx⟩, s)) ∧ ∀ i : Idx,
        Encodable.encode i ≤ Encodable.encode (x.1.length, x.2) →
        |c i (H (⟨_, hx⟩, s)) - h (H (⟨_, hx⟩, s)) * crd i (yy x.1)| <
          h (H (⟨_, hx⟩, s)) * (1 / ((Encodable.encode (x.1.length, x.2) : ℝ) + 1)) := by
    rintro ⟨j, l⟩
    set N := Encodable.encode (j.length, l)
    let O : Set Z := {z | 0 < h z} ∩ ⋂ i ∈ {i : Idx | Encodable.encode i ≤ N},
      {z | |c i z - h z * crd i (yy j)| < h z * (1 / ((N : ℝ) + 1))}
    have hfin : {i : Idx | Encodable.encode i ≤ N}.Finite :=
      (Set.finite_Iic N).preimage Encodable.encode_injective.injOn
    have hO : IsOpen O := by
      refine (isOpen_lt continuous_const hh).inter (hfin.isOpen_biInter fun i _ => ?_)
      exact isOpen_lt (((hc i).sub (hh.mul continuous_const)).abs) (hh.mul continuous_const)
    have hp : q (yy j, ht l) ∈ O := by
      refine ⟨?_, ?_⟩
      · simpa [hhq] using ht_pos l
      · simp only [mem_iInter, mem_setOf_eq]
        intro i _
        rw [hcq, hhq]
        simp only [sub_self, abs_zero]
        have := ht_pos l
        positivity
    have hev := small_paths hW hdiag H hconst _ hO hp
    have ht1 : Tendsto (fun m => (q (bb j l m, ht l), q (yy j, ht l))) atTop
        (𝓝 (q (yy j, ht l), q (yy j, ht l))) := by
      refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      exact (hq.continuous.tendsto _).comp ((bb_tendsto j l).prodMk_nhds tendsto_const_nhds)
    obtain ⟨m, hx, hs⟩ := (ht1.eventually hev).exists
    refine ⟨m, hx, fun s => ⟨(hs s).1, fun i hi => ?_⟩⟩
    have := (hs s).2
    simp only [mem_iInter, mem_setOf_eq] at this
    exact this i hi
  choose g hgW hgp using step1
  obtain ⟨L, hL, hLq⟩ := descend hq hrel (fun a => (a.2 : ℝ) * lam g a.1)
    ((continuous_subtype_val.comp continuous_snd).mul ((lam_cont g).comp continuous_fst))
    (fun a ha => by simp [ha])
  -- step 2: the crossing points
  have step2 : ∀ k : ℕ × ℕ, ∃ s : I, ∃ a : V × I,
      q a = H (⟨_, hgW (seg g k.1, k.2)⟩, s) ∧ 0 < (a.2 : ℝ) ∧ lam g a.1 = 1 / 2 := by
    intro k
    let P : I → Z := fun s => H (⟨_, hgW (seg g k.1, k.2)⟩, s)
    have hP : Continuous P := H.continuous.comp (by fun_prop)
    have hpos : ∀ s, 0 < h (P s) := fun s => (hgp (seg g k.1, k.2) s).1
    have hρ : Continuous fun s => L (P s) / h (P s) :=
      (hL.comp hP).div (hh.comp hP) fun s => (hpos s).ne'
    have h0 : L (P 0) / h (P 0) = 0 := by
      have : P 0 = q (bb (seg g k.1) k.2 (g (seg g k.1, k.2)), ht k.2) :=
        (hends ⟨_, hgW (seg g k.1, k.2)⟩).1
      rw [this, hLq, lam_bb]
      simp
    have h1 : L (P 1) / h (P 1) = 1 := by
      have : P 1 = q (yy (seg g k.1), ht k.2) := (hends ⟨_, hgW (seg g k.1, k.2)⟩).2
      rw [this, hLq, hhq, lam_yy, mul_one]
      exact div_self (ht_pos k.2).ne'
    have hmem : (1 / 2 : ℝ) ∈ Icc (L (P 0) / h (P 0)) (L (P 1) / h (P 1)) := by
      rw [h0, h1]
      constructor <;> norm_num
    obtain ⟨s, hs⟩ := intermediate_value_univ (0 : I) 1 hρ hmem
    obtain ⟨a, ha⟩ := hq.surjective (P s)
    have hapos : 0 < (a.2 : ℝ) := by
      have := hpos s
      rwa [← ha, hhq] at this
    refine ⟨s, a, ha, hapos, ?_⟩
    simp only at hs
    rw [← ha, hLq, hhq] at hs
    rwa [mul_div_cancel_left₀ _ hapos.ne'] at hs
  choose s a haq hapos halam using step2
  -- step 3: the crossing points form a closed set
  have hlf : LocallyFinite fun k => ({a k} : Set (V × I)) := by
    have hw := w_locallyFinite g (fun k => (a k).1) halam (by
      intro k i hi
      have h1 := (hgp (seg g k.1, k.2) (s k)).2 i (by simpa [seg_length] using hi)
      rw [← haq k, hcq, hhq] at h1
      simp only [seg_length] at h1
      rw [← mul_sub, abs_mul, abs_of_pos (hapos k)] at h1
      exact lt_of_mul_lt_mul_left h1 (hapos k).le)
    refine (hw.preimage_continuous (continuous_fst : Continuous (Prod.fst : V × I → V))).subset ?_
    intro k x hx
    rw [mem_singleton_iff] at hx
    simp [hx]
  have hclosed : IsClosed (range fun k => q (a k)) := by
    rw [← hq.isClosed_preimage]
    have : q ⁻¹' (range fun k => q (a k)) = ⋃ k, ({a k} : Set (V × I)) := by
      ext x
      simp only [mem_preimage, mem_range, mem_iUnion, mem_singleton_iff]
      refine exists_congr fun k => ?_
      rw [hrel]
      constructor
      · rintro (h1 | h1)
        · exact h1.symm
        · exact absurd h1.1 (fun h2 => by have := hapos k; rw [h2] at this; simp at this)
      · intro h1
        exact Or.inl h1.symm
    rw [this]
    exact hlf.isClosed_iUnion fun k => isClosed_singleton
  -- step 4: a neighbourhood of the apex
  have hapex : q (0, 0) ∈ (range fun k => q (a k))ᶜ := by
    rintro ⟨k, hk⟩
    have h1 : h (q (a k)) = h (q (0, 0)) := congrArg h hk
    rw [hhq, hhq] at h1
    have := hapos k
    rw [h1] at this
    simp at this
  have hev := small_paths hW hdiag H hconst _ hclosed.isOpen_compl hapex
  rw [nhds_prod_eq] at hev
  obtain ⟨N, hN, hNN⟩ := Filter.eventually_prod_self_iff'.mp hev
  -- step 5
  have hN0 : ∀ v : V, q ⁻¹' N ∈ 𝓝 (v, (0 : I)) := by
    intro v
    apply hq.continuous.continuousAt.preimage_mem_nhds
    have : q (v, 0) = q (0, 0) := (hrel _ _).mpr (Or.inr ⟨rfl, rfl⟩)
    rwa [this]
  have h0 := hN0 0
  rw [nhds_prod_eq, Filter.mem_prod_iff] at h0
  obtain ⟨A, hA, B, hB, hAB⟩ := h0
  have hbr := (bb_branch g).eventually hA
  rw [eventually_comap] at hbr
  obtain ⟨n, hn⟩ := hbr.exists
  have hl1 : ∀ᶠ l in atTop, ht l ∈ B := ht_tendsto.eventually hB
  have hl2 : ∀ᶠ l in atTop, (yy (seg g n), ht l) ∈ q ⁻¹' N :=
    ((tendsto_const_nhds (x := yy (seg g n))).prodMk_nhds ht_tendsto).eventually (hN0 _)
  obtain ⟨l, hl1, hl2⟩ := (hl1.and hl2).exists
  have hb : q (bb (seg g n) l (g (seg g n, l)), ht l) ∈ N := hAB ⟨hn (n, l) rfl, hl1⟩
  obtain ⟨hx, hs⟩ := hNN _ hb _ hl2
  exact hs (s (n, l)) ⟨(n, l), haq (n, l)⟩

end Cone

end GluingCounterexample


namespace GluingCounterexample

section Hypotheses

universe u v w

/-- A regular space that is a continuous image of a second countable space is perfectly normal. -/
lemma perfectlyNormal_of_image {S T : Type*} [TopologicalSpace S] [SecondCountableTopology S]
    [TopologicalSpace T] [RegularSpace T] (f : S → T) (hf : Continuous f)
    (hs : Function.Surjective f) : NormalSpace T ∧ ∀ s : Set T, IsClosed s → IsGδ s := by
  haveI : HereditarilyLindelofSpace T := HereditarilyLindelofSpace.of_forall_isOpen fun U _ => by
    have h := (HereditarilyLindelofSpace.isLindelof (f ⁻¹' U)).image hf
    rwa [image_preimage_eq _ hs] at h
  refine ⟨inferInstance, fun C hC => ?_⟩
  have h1 : ∀ x : (Cᶜ : Set T), ∃ K ∈ 𝓝 (x : T), IsClosed K ∧ K ⊆ Cᶜ := fun x =>
    exists_mem_nhds_isClosed_subset (hC.isOpen_compl.mem_nhds x.2)
  choose K hK hKc hKs using h1
  obtain ⟨t, ht, htU⟩ := (HereditarilyLindelofSpace.isLindelof (Cᶜ : Set T)).elim_countable_subcover
    (fun x : (Cᶜ : Set T) => interior (K x)) (fun x => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hK ⟨x, hx⟩)⟩)
  have h2 : C = ⋂ x ∈ t, (K x)ᶜ := by
    ext y
    simp only [mem_iInter, mem_compl_iff]
    constructor
    · intro hy x _ hyK
      exact hKs x hyK hy
    · intro hy
      by_contra hyC
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (htU hyC)
      exact hy x hx (interior_subset hyx)
  rw [h2]
  exact .biInter ht fun x _ => (hKc x).isOpen_compl.isGδ

/-- A real topological vector space spanned by a countable family is a continuous image of a second
countable space. -/
lemma exists_secondCountable_surj {ι E : Type} [Countable ι] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (b : ι → E)
    (hb : ∀ v : E, ∃ s : Finset ι, ∃ x : ι → ℝ, v = ∑ i ∈ s, x i • b i) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : SecondCountableTopology S) (f : S → E),
      Continuous f ∧ Function.Surjective f := by
  refine ⟨Σ _ : Finset ι, (ι → ℝ), inferInstance, inferInstance,
    fun p => ∑ i ∈ p.1, p.2 i • b i, ?_, ?_⟩
  · refine continuous_sigma fun s => ?_
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  · intro v
    obtain ⟨s, x, h⟩ := hb v
    exact ⟨⟨s, x⟩, h.symm⟩

/-- the segment in the unit interval -/
def seI (a b s : I) : I := ⟨(1 - (s : ℝ)) * a + s * b, by
  have h1 := a.2; have h2 := b.2; have h3 := s.2
  constructor
  · have := mul_nonneg (sub_nonneg.mpr h3.2) h1.1
    have := mul_nonneg h3.1 h2.1
    linarith
  · have := mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.mpr h3.2)
    have := mul_le_mul_of_nonneg_left h2.2 h3.1
    linarith⟩

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- straight segments in `E × I` -/
def segH (p : (ULift.{v} (E × I) × ULift.{v} (E × I)) × I) : ULift.{v} (E × I) :=
  ⟨((1 - (p.2 : ℝ)) • p.1.1.down.1 + (p.2 : ℝ) • p.1.2.down.1,
    seI p.1.1.down.2 p.1.2.down.2 p.2)⟩

lemma segH_cont : Continuous (segH.{v} (E := E)) := by
  refine continuous_uliftUp.comp (Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _))
  · fun_prop
  · fun_prop

/-- `E × I`, in any universe, is uniformly locally connected by straight segments. -/
lemma cyl_ulc : ∃ U : Set (ULift.{v} (E × I) × ULift.{v} (E × I)), IsOpen U ∧
    (∀ x, (x, x) ∈ U) ∧ ∃ H : C(U × unitInterval, ULift.{v} (E × I)),
      (∀ p : U, H (p, 0) = p.val.1 ∧ H (p, 1) = p.val.2) ∧
      ∀ p : U, p.val.1 = p.val.2 → ∀ t : unitInterval, H (p, t) = p.val.1 := by
  refine ⟨univ, isOpen_univ, fun _ => mem_univ _,
    ⟨segH ∘ Prod.map Subtype.val id, segH_cont.comp (continuous_subtype_val.prodMap continuous_id)⟩,
    ?_, ?_⟩
  · rintro ⟨⟨x, y⟩, _⟩
    constructor
    · change segH ((x, y), 0) = x
      apply ULift.ext
      apply Prod.ext
      · simp [segH]
      · apply Subtype.ext
        simp [segH, seI]
    · change segH ((x, y), 1) = y
      apply ULift.ext
      apply Prod.ext
      · simp [segH]
      · apply Subtype.ext
        simp [segH, seI]
  · rintro ⟨⟨x, y⟩, _⟩ hp t
    change x = y at hp
    subst hp
    change segH ((x, x), t) = x
    apply ULift.ext
    apply Prod.ext
    · simp only [segH]
      rw [← add_smul]
      simp
    · apply Subtype.ext
      simp only [segH, seI]
      ring

/-- the inclusion of the bottom -/
def bot (a : ULift.{u} E) : ULift.{v} (E × I) := ⟨(a.down, 0)⟩

lemma bot_range (x : ULift.{v} (E × I)) : x ∈ range (bot.{u, v} (E := E)) ↔ x.down.2 = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro h
    exact ⟨⟨x.down.1⟩, ULift.ext _ _ (Prod.ext rfl h.symm)⟩

lemma bot_closedEmbedding [T2Space E] : IsClosedEmbedding (bot.{u, v} (E := E)) := by
  refine Function.LeftInverse.isClosedEmbedding (g := bot) (f := fun x => ⟨x.down.1⟩)
    (fun a => rfl) ?_ ?_
  · exact continuous_uliftUp.comp (continuous_fst.comp continuous_uliftDown)
  · exact continuous_uliftUp.comp (continuous_uliftDown.prodMk continuous_const)

/-- truncated difference in the unit interval -/
def tsI (a b : I) : I := ⟨max ((a : ℝ) - b) 0, le_max_right _ _,
  max_le (by linarith [a.2.2, b.2.1]) zero_le_one⟩

lemma bot_retraction :
    ∃ r : C(ULift.{v} (E × I) × unitInterval,
        {p : ULift.{v} (E × I) × unitInterval | p.2 = 0 ∨ p.1 ∈ range (bot.{u, v} (E := E))}),
      ∀ p : {p : ULift.{v} (E × I) × unitInterval | p.2 = 0 ∨ p.1 ∈ range (bot.{u, v} (E := E))},
        (r p.val).val = p.val := by
  refine ⟨⟨fun p => ⟨(⟨(p.1.down.1, tsI p.1.down.2 p.2)⟩, tsI p.2 p.1.down.2), ?_⟩, ?_⟩, ?_⟩
  · change _ = _ ∨ _
    rw [bot_range]
    rcases le_total (p.1.down.2 : ℝ) p.2 with h | h
    · right
      apply Subtype.ext
      simp [tsI, h]
    · left
      apply Subtype.ext
      simp [tsI, h]
  · refine Continuous.subtype_mk (Continuous.prodMk (continuous_uliftUp.comp
      (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _)))
      (Continuous.subtype_mk (by fun_prop) _)) _
  · rintro ⟨⟨⟨v, t⟩, s⟩, hp⟩
    have hp' : s = 0 ∨ t = 0 := by
      rcases hp with h | h
      · exact Or.inl h
      · exact Or.inr ((bot_range _).mp h)
    have ht := t.2.1
    have hs := s.2.1
    rcases hp' with rfl | rfl
    · apply Prod.ext
      · apply ULift.ext
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          simp [tsI, ht]
      · apply Subtype.ext
        simp [tsI, ht]
    · apply Prod.ext
      · apply ULift.ext
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          simp [tsI, hs]
      · apply Subtype.ext
        simp [tsI, hs]

/-- the gluing relation of the statement, for the collapse of the bottom -/
abbrev Adj (E : Type) : Type (max v w) :=
  Quot (fun p q : ULift.{v} (E × I) ⊕ PUnit.{w + 1} =>
    ∃ a : ULift.{u} E, p = Sum.inl (bot.{u, v} a) ∧ q = Sum.inr PUnit.unit)

/-- the projection from the cylinder -/
def qq (p : E × I) : Adj.{u, v, w} E := Quot.mk _ (Sum.inl ⟨p⟩)

lemma qq_bot (x : E) : qq.{u, v, w} (x, 0) = Quot.mk _ (Sum.inr PUnit.unit) :=
  Quot.sound ⟨⟨x⟩, rfl, rfl⟩

open Classical in
lemma qq_rel (a b : E × I) :
    qq.{u, v, w} a = qq.{u, v, w} b ↔ a = b ∨ (a.2 = 0 ∧ b.2 = 0) := by
  constructor
  · intro h
    let F : Adj.{u, v, w} E → Option (E × I) := Quot.lift
      (Sum.elim (fun x => if x.down.2 = 0 then none else some x.down) fun _ => none) (by
        rintro p q ⟨a, rfl, rfl⟩
        simp [bot])
    have h2 : (if a.2 = 0 then none else some a) = (if b.2 = 0 then none else some b) :=
      congrArg F h
    by_cases ha : a.2 = 0
    · by_cases hb : b.2 = 0
      · exact Or.inr ⟨ha, hb⟩
      · simp [ha, hb] at h2
    · by_cases hb : b.2 = 0
      · simp [ha, hb] at h2
      · left
        simpa [ha, hb] using h2
  · rintro (rfl | ⟨ha, hb⟩)
    · rfl
    · obtain ⟨x, t⟩ := a
      obtain ⟨y, s⟩ := b
      simp only at ha hb
      subst ha hb
      rw [qq_bot, qq_bot]

lemma qq_quot [Nonempty E] : IsQuotientMap (qq.{u, v, w} (E := E)) := by
  have hc : Continuous (qq.{u, v, w} (E := E)) :=
    continuous_quot_mk.comp (continuous_inl.comp continuous_uliftUp)
  rw [isQuotientMap_iff_isClosed]
  refine ⟨?_, fun s => ⟨fun h => h.preimage hc, fun h => ?_⟩⟩
  · rintro ⟨x | y⟩
    · exact ⟨x.down, rfl⟩
    · obtain ⟨e⟩ := ‹Nonempty E›
      exact ⟨(e, 0), qq_bot e⟩
  · rw [← isQuotientMap_quot_mk.isClosed_preimage, isClosed_sum_iff]
    exact ⟨h.preimage continuous_uliftDown, isClosed_discrete _⟩

/-- collapsing the bottom of a normal Hausdorff cylinder gives a regular space -/
lemma cone_regular {Z : Type*} [TopologicalSpace Z] [T2Space E] [NormalSpace (E × I)]
    {q : E × I → Z} (hq : IsQuotientMap q)
    (hrel : ∀ a b, q a = q b ↔ a = b ∨ (a.2 = 0 ∧ b.2 = 0)) : RegularSpace Z := by
  have hbot : IsClosed {a : E × I | a.2 = 0} := isClosed_eq continuous_snd continuous_const
  have hcl : IsClosedMap q := by
    intro C hC
    rw [← hq.isClosed_preimage]
    by_cases h : ∃ c ∈ C, c.2 = 0
    · obtain ⟨c, hc, hc0⟩ := h
      convert hC.union hbot using 1
      ext x
      simp only [mem_preimage, mem_image, hrel, mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl | h2⟩
        · exact Or.inl hy
        · exact Or.inr h2.2
      · rintro (h1 | h1)
        · exact ⟨x, h1, Or.inl rfl⟩
        · exact ⟨c, hc, Or.inr ⟨hc0, h1⟩⟩
    · convert hC using 1
      ext x
      simp only [mem_preimage, mem_image, hrel]
      constructor
      · rintro ⟨y, hy, rfl | h2⟩
        · exact hy
        · exact absurd ⟨y, hy, h2.1⟩ h
      · intro h1
        exact ⟨x, h1, Or.inl rfl⟩
  haveI : T1Space Z := ⟨fun z => by
    obtain ⟨a, rfl⟩ := hq.surjective z
    simpa using hcl _ (isClosed_singleton (x := a))⟩
  haveI : NormalSpace Z := by
    refine ⟨fun s t hs ht hst => ?_⟩
    obtain ⟨U, V, hU, hV, hsU, htV, hUV⟩ := NormalSpace.normal (q ⁻¹' s) (q ⁻¹' t)
      (hs.preimage hq.continuous) (ht.preimage hq.continuous) (hst.preimage q)
    refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hcl _ hU.isClosed_compl).isOpen_compl,
      (hcl _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
    · rintro z hz ⟨a, ha, rfl⟩
      exact ha (hsU hz)
    · rintro z hz ⟨a, ha, rfl⟩
      exact ha (htV hz)
    · rw [Set.disjoint_left]
      intro z hz1 hz2
      obtain ⟨a, rfl⟩ := hq.surjective z
      have h1 : a ∈ U := by
        by_contra h
        exact hz1 ⟨a, h, rfl⟩
      have h2 : a ∈ V := by
        by_contra h
        exact hz2 ⟨a, h, rfl⟩
      exact Set.disjoint_left.mp hUV h1 h2
  infer_instance

end Hypotheses

end GluingCounterexample

namespace GluingCounterexample

universe v

lemma V_span (v : V) : ∃ s : Finset Idx, ∃ x : Idx → ℝ, v = ∑ i ∈ s, x i • bas i := by
  refine ⟨Finsupp.support v, fun i => crd i v, ?_⟩
  have h := (Finsupp.sum_single (v : Idx →₀ ℝ)).symm
  refine h.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  change Finsupp.single i (crd i v) = (crd i v) • Finsupp.single i (1 : ℝ)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

instance cyl_t3 : T3Space (ULift.{v} (V × I)) := Homeomorph.ulift.isEmbedding.t3Space

end GluingCounterexample

open GluingCounterexample in
/-- The gluing statement fails: the cone, with the quotient topology, over a suitable
countable-dimensional topological vector space is not uniformly locally connected. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_216075.main) := by
  intro hmain
  obtain ⟨S, _, _, f, hf, hfs⟩ := exists_secondCountable_surj bas V_span
  have hfI : Continuous (Prod.map f (id : I → I)) := hf.prodMap continuous_id
  have hfIs : Function.Surjective (Prod.map f (id : I → I)) := hfs.prodMap Function.surjective_id
  have hN : NormalSpace (V × I) := (perfectlyNormal_of_image _ hfI hfIs).1
  have hu : Continuous fun p : S × I => (ULift.up (Prod.map f id p) : ULift (V × I)) :=
    continuous_uliftUp.comp hfI
  have hus : Function.Surjective fun p : S × I => (ULift.up (Prod.map f id p) : ULift (V × I)) :=
    ULift.up_surjective.comp hfIs
  have hRZ := cone_regular (E := V) qq_quot qq_rel
  have hz := qq_quot (E := V) |>.continuous.comp hfI
  have hzs := (qq_quot (E := V)).surjective.comp hfIs
  have hZ := hmain (ULift V) (ULift (V × I)) PUnit bot (fun _ => PUnit.unit)
    ⟨bot_closedEmbedding, bot_retraction⟩ continuous_const
    (perfectlyNormal_of_image _ hu hus)
    (perfectlyNormal_of_image (id : PUnit → PUnit) continuous_id Function.surjective_id)
    (perfectlyNormal_of_image _ (hu.prodMap hu) (hus.prodMap hus))
    (perfectlyNormal_of_image (id : PUnit × PUnit → PUnit × PUnit) continuous_id
      Function.surjective_id)
    cyl_ulc
    ⟨univ, isOpen_univ, fun _ => mem_univ _, ⟨fun _ => PUnit.unit, continuous_const⟩,
      fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
    (perfectlyNormal_of_image _ (hz.prodMap hz) (hzs.prodMap hzs))
  exact cone_not_ulc qq_quot qq_rel hZ
