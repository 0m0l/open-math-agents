import OMAStatements.S_mo_215061
namespace OMA.X_mo_215061

open Set Complex
open OMA.S_mo_215061

abbrev P := Equiv.Perm (Fin 4)
abbrev V := P → ℝ
abbrev M := Matrix (Fin 4) (Fin 4) ℂ

def face (ok : P → Prop) : Set V :=
  {t ∈ stdSimplex ℝ P | ∀ σ, ¬ ok σ → t σ = 0}

lemma face_subset {p q : P → Prop} (h : ∀ σ, p σ → q σ) :
    face p ⊆ face q := by
  intro t ht
  exact ⟨ht.1, fun σ hq => ht.2 σ (fun hp => hq (h σ hp))⟩

lemma convex_face (p : P → Prop) : Convex ℝ (face p) := by
  intro u hu v hv a b ha hb hab
  refine ⟨convex_stdSimplex ℝ P hu.1 hv.1 ha hb hab, ?_⟩
  intro σ hs
  change a * u σ + b * v σ = 0
  simp [hu.2 σ hs, hv.2 σ hs]

lemma face_simplex (p : P → Prop) : face p ⊆ stdSimplex ℝ P := fun _ h => h.1

noncomputable def vertex (σ : P) : V := Pi.single σ 1

lemma vertex_mem {ok : P → Prop} {σ : P} (h : ok σ) : vertex σ ∈ face ok := by
  classical
  refine ⟨single_mem_stdSimplex ℝ σ, fun τ ht => ?_⟩
  have hne : σ ≠ τ := fun e => ht (e ▸ h)
  simp [vertex, Ne.symm hne]

lemma exists_log {s : Set V} (hs : Convex ℝ s) (hne : s.Nonempty)
    {f : V → ℂ} (hf : ContinuousOn f s) (hn : ∀ t ∈ s, f t ≠ 0) :
    ∃ l : V → ℂ, ContinuousOn l s ∧ ∀ t ∈ s, exp (l t) = f t := by
  classical
  let : ContractibleSpace s := hs.contractibleSpace hne
  let : LocallyPathConnectedSpace s := hs.locallyPathConnectedSpace
  obtain ⟨x, hx⟩ := hne
  let F : C(s, ℂ) := ⟨s.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨L, hL, _⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := ⟨x, hx⟩) (exp_log (hn x hx)) (fun t => hn t t.2)
  let l : V → ℂ := fun t => if ht : t ∈ s then L ⟨t, ht⟩ else 0
  refine ⟨l, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · have h : s.domRestrict l = (L : s → ℂ) := by
      funext t
      simp [l, Set.domRestrict, t.2]
    rw [h]
    exact L.continuous
  · intro t ht
    simpa [l, ht, F, Function.comp_def, Set.domRestrict] using congrFun hL.2 (⟨t, ht⟩ : s)

lemma log_difference {s : Set V} (hs : Convex ℝ s) {u v : V} (hu : u ∈ s) (hv : v ∈ s)
    {l m : V → ℂ} (hl : ContinuousOn l s) (hm : ContinuousOn m s)
    (h : ∀ t ∈ s, exp (l t) = exp (m t)) :
    l u - m u = l v - m v := by
  let : ContractibleSpace s := hs.contractibleSpace ⟨u, hu⟩
  let : LocallyPathConnectedSpace s := hs.locallyPathConnectedSpace
  let F : C(s, ℂ) := ⟨fun t => exp (l t - m t),
    continuous_exp.comp (continuousOn_iff_continuous_domRestrict.mp (hl.sub hm))⟩
  have hF (t : s) : F t = 1 := by simp [F, exp_sub, h t t.2]
  let a : s := ⟨u, hu⟩
  obtain ⟨L, _, huniq⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := a) (e₀ := l u - m u) rfl (fun t => by simp [hF])
  let L₁ : C(s, ℂ) := ⟨s.domRestrict (fun t => l t - m t),
    continuousOn_iff_continuous_domRestrict.mp (hl.sub hm)⟩
  let L₂ : C(s, ℂ) := ⟨fun _ => l u - m u, continuous_const⟩
  have h₁ : L₁ = L := huniq L₁ ⟨rfl, rfl⟩
  have h₂ : L₂ = L := huniq L₂ ⟨rfl, by
    funext t
    change F a = F t
    rw [hF, hF]⟩
  exact congrArg (fun g : C(s, ℂ) => g ⟨v, hv⟩) (h₂.trans h₁.symm)

def Admissible (f : V → M) : Prop :=
  ∀ t ∈ stdSimplex ℝ P, (f t).det ≠ 0 ∧ ∀ i j, f t i j ≠ 0 → birkhoff t i j ≠ 0

lemma entry_zero {f : V → M} (hf : Admissible f) {ok : P → Prop}
    {t : V} (ht : t ∈ face ok) {i j : Fin 4} (h : ∀ σ, ok σ → σ i ≠ j) :
    f t i j = 0 := by
  classical
  by_contra hn
  apply (hf t ht.1).2 i j hn
  unfold birkhoff
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hok : ok σ
  · simp [Equiv.Perm.permMatrix, h σ hok]
  · simp [ht.2 σ hok]

lemma entry_ne_zero {f : V → M} (hf : Admissible f)
    {i j : Fin 4} {t : V} (ht : t ∈ face (fun σ => σ i = j)) : f t i j ≠ 0 := by
  intro h
  apply (hf t ht.1).1
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro k
  by_cases hkj : k = j
  · simpa [hkj] using h
  · exact entry_zero hf ht (fun σ hs => by simpa [hs] using Ne.symm hkj)

def signC {ι : Type} [DecidableEq ι] [Fintype ι] (σ : Equiv.Perm ι) : ℂ :=
  ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

lemma sign_ne_zero {ι : Type} [DecidableEq ι] [Fintype ι] (σ : Equiv.Perm ι) :
    signC σ ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [signC, h]

lemma det_monomial {ι : Type} [DecidableEq ι] [Fintype ι] (A : Matrix ι ι ℂ)
    (σ : Equiv.Perm ι) (hzero : ∀ i j, j ≠ σ i → A i j = 0) :
    A.det = signC σ * ∏ i, A i (σ i) := by
  have hd : A.submatrix id σ = Matrix.diagonal (fun i => A i (σ i)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simpa [Matrix.submatrix_apply, Matrix.diagonal, h] using
        hzero i (σ j) (fun hj => h (σ.injective hj).symm)
  have he := congrArg Matrix.det hd
  rw [Matrix.det_permute', Matrix.det_diagonal] at he
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [signC, h] using he
  · simp only [signC, h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul] at he ⊢
    linear_combination -he

lemma det_vertex {f : V → M} (hf : Admissible f) (σ : P) :
    (f (vertex σ)).det = signC σ * ∏ i, f (vertex σ) i (σ i) := by
  have hm : vertex σ ∈ face (fun τ => τ = σ) := vertex_mem rfl
  exact det_monomial _ σ (fun i j h => entry_zero hf hm (fun τ ht => ht.symm ▸ Ne.symm h))

def fixed (i j : Fin 4) : Set V := face (fun σ => σ i = j)

abbrev Split := Fin 2 ⊕ Fin 2

def flip (a : Bool) : Equiv.Perm (Fin 2) :=
  if a then Equiv.swap 0 1 else 1

def rect (e : Split ≃ Fin 4) (p : P) (a b : Bool) : P :=
  p * (e.symm.trans ((Equiv.sumCongr (flip a) (flip b)).trans e))

lemma rect_left (e : Split ≃ Fin 4) (p : P) (a b : Bool) (i : Fin 2) :
    rect e p a b (e (.inl i)) = p (e (.inl (flip a i))) := by
  simp [rect, Equiv.Perm.coe_mul]

lemma rect_right (e : Split ≃ Fin 4) (p : P) (a b : Bool) (i : Fin 2) :
    rect e p a b (e (.inr i)) = p (e (.inr (flip b i))) := by
  simp [rect, Equiv.Perm.coe_mul]

noncomputable def block (f : V → M) (p : P) (a : Fin 2 → Fin 4) (t : V) :
    Matrix (Fin 2) (Fin 2) ℂ := (f t).submatrix a (p ∘ a)

lemma block_continuous {f : V → M} (hf : ContinuousOn f (stdSimplex ℝ P))
    (p : P) (a : Fin 2 → Fin 4) {s : Set V} (hs : s ⊆ stdSimplex ℝ P) :
    ContinuousOn (fun t => (block f p a t).det) s := by
  have hf' := hf.mono hs
  rw [continuousOn_iff_continuous_domRestrict] at hf' ⊢
  have hc (i j : Fin 2) : Continuous (fun t : s => f t (a i) (p (a j))) :=
    (continuous_apply (p (a j))).comp ((continuous_apply (a i)).comp hf')
  exact (continuous_matrix hc).matrix_det

lemma side_diff {f : V → M} (hf : Admissible f) {p : P} {a : Fin 2 → Fin 4}
    (ha : Function.Injective a) {w : Equiv.Perm (Fin 2)} {ok : P → Prop}
    (hfix : ∀ σ, ok σ → ∀ i, σ (a i) = p (a (w i)))
    {b : Fin 4 → Fin 4 → V → ℂ}
    (hb : ∀ i j, ContinuousOn (b i j) (fixed i j))
    (hbe : ∀ i j, ∀ t ∈ fixed i j, exp (b i j t) = f t i j)
    {g : V → ℂ} (hg : ContinuousOn g (face ok))
    (hge : ∀ t ∈ face ok, exp (g t) = (block f p a t).det)
    {u v : V} (hu : u ∈ face ok) (hv : v ∈ face ok) :
    g u - (∑ i, b (a i) (p (a (w i))) u) =
    g v - (∑ i, b (a i) (p (a (w i))) v) := by
  classical
  have hc (i : Fin 2) : face ok ⊆ fixed (a i) (p (a (w i))) :=
    face_subset (fun σ hs => hfix σ hs i)
  let B : V → ℂ := fun t => log (signC w) + ∑ i, b (a i) (p (a (w i))) t
  have hB : ContinuousOn B (face ok) :=
    continuousOn_const.add (continuousOn_finsetSum _ (fun i _ => (hb _ _).mono (hc i)))
  have he : ∀ t ∈ face ok, exp (g t) = exp (B t) := by
    intro t ht
    rw [hge t ht]
    have hd := det_monomial (block f p a t) w (fun i j h =>
      entry_zero hf ht (fun σ hσ => by
        rw [hfix σ hσ i]
        exact fun hij => h (ha (p.injective hij)).symm))
    rw [hd]
    simp [B, exp_add, exp_log (sign_ne_zero w),
      hbe _ _ _ (hc _ ht), block, Matrix.submatrix_apply]
  have h := log_difference (convex_face ok) hu hv hg hB he
  dsimp [B] at h
  linear_combination h

lemma rect_det {f : V → M} (hf : Admissible f) (e : Split ≃ Fin 4) (p : P)
    {t : V} (ht : t ∈ face (fun σ => ∃ a b, σ = rect e p a b)) :
    signC p * (f t).det =
      (block f p (e ∘ Sum.inl) t).det * (block f p (e ∘ Sum.inr) t).det := by
  classical
  let A := (f t).submatrix e (p ∘ e)
  have hx : A = Matrix.fromBlocks
      (block f p (e ∘ Sum.inl) t) 0
      (A.submatrix Sum.inr Sum.inl) (block f p (e ∘ Sum.inr) t) := by
    ext (i | i) (j | j)
    · rfl
    · change f t (e (.inl i)) (p (e (.inr j))) = 0
      exact entry_zero hf ht (fun σ h => by
        obtain ⟨a, b, rfl⟩ := h
        rw [rect_left]
        exact fun h => by cases e.injective (p.injective h))
    · rfl
    · rfl
  have hA : A.det = signC p * (f t).det := by
    change (((f t).submatrix id p).submatrix e e).det = _
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_permute']
    rfl
  rw [← hA, hx, Matrix.det_fromBlocks_zero₁₂]

-- On a face of two independent swaps, the determinant factors into two block determinants.
lemma rect_relation {f : V → M} (hf : Admissible f)
    (hfc : ContinuousOn f (stdSimplex ℝ P)) {l : V → ℂ}
    (hl : ContinuousOn l (stdSimplex ℝ P)) (hle : ∀ t ∈ stdSimplex ℝ P, exp (l t) = (f t).det)
    {b : Fin 4 → Fin 4 → V → ℂ}
    (hb : ∀ i j, ContinuousOn (b i j) (fixed i j))
    (hbe : ∀ i j, ∀ t ∈ fixed i j, exp (b i j t) = f t i j)
    (e : Split ≃ Fin 4) (p : P) :
    let z (σ : P) := l (vertex σ) - ∑ i, b i (σ i) (vertex σ)
    z (rect e p false false) - z (rect e p true false) -
      z (rect e p false true) + z (rect e p true true) = 0 := by
  classical
  dsimp only
  let ok : P → Prop := fun σ => ∃ a b, σ = rect e p a b
  let t (a b : Bool) := vertex (rect e p a b)
  have ht (a b : Bool) : t a b ∈ face ok := vertex_mem ⟨a, b, rfl⟩
  have hn (x : V) (hx : x ∈ face ok) :
      (block f p (e ∘ Sum.inl) x).det * (block f p (e ∘ Sum.inr) x).det ≠ 0 :=
    rect_det hf e p hx ▸ mul_ne_zero (sign_ne_zero p) (hf x hx.1).1
  obtain ⟨g, hg, hge⟩ := exists_log (convex_face ok) ⟨_, ht false false⟩
    (block_continuous hfc p (e ∘ Sum.inl) (face_simplex ok))
    (fun x hx h => hn x hx (by rw [h, zero_mul]))
  obtain ⟨k, hk, hke⟩ := exists_log (convex_face ok) ⟨_, ht false false⟩
    (block_continuous hfc p (e ∘ Sum.inr) (face_simplex ok))
    (fun x hx h => hn x hx (by rw [h, mul_zero]))
  have hmul (x : V) (hx : x ∈ face ok) :
      exp (log (signC p) + l x) = exp (g x + k x) := by
    rw [exp_add, exp_add, exp_log (sign_ne_zero p), hle x hx.1, hge x hx, hke x hx]
    exact rect_det hf e p hx
  have hshift (a b : Bool) :=
    log_difference (convex_face ok) (ht a b) (ht false false)
      (continuousOn_const.add (hl.mono (face_simplex ok))) (hg.add hk) hmul
  have hleft (a : Bool) :
      g (t a false) - (∑ i : Fin 2, b (e (.inl i)) (p (e (.inl (flip a i)))) (t a false)) =
      g (t a true) - (∑ i : Fin 2, b (e (.inl i)) (p (e (.inl (flip a i)))) (t a true)) := by
    let o : P → Prop := fun σ => ∃ b, σ = rect e p a b
    have ho : face o ⊆ face ok := face_subset (fun σ ⟨b, h⟩ => ⟨a, b, h⟩)
    exact side_diff hf (e.injective.comp Sum.inl_injective)
      (ok := o) (fun σ ⟨b, h⟩ i => h.symm ▸ rect_left e p a b i)
      hb hbe (hg.mono ho) (fun x hx => hge x (ho hx))
      (vertex_mem ⟨false, rfl⟩) (vertex_mem ⟨true, rfl⟩)
  have hright (b' : Bool) :
      k (t false b') - (∑ i : Fin 2, b (e (.inr i)) (p (e (.inr (flip b' i)))) (t false b')) =
      k (t true b') - (∑ i : Fin 2, b (e (.inr i)) (p (e (.inr (flip b' i)))) (t true b')) := by
    let o : P → Prop := fun σ => ∃ a, σ = rect e p a b'
    have ho : face o ⊆ face ok := face_subset (fun σ ⟨a, h⟩ => ⟨a, b', h⟩)
    exact side_diff hf (e.injective.comp Sum.inr_injective)
      (ok := o) (fun σ ⟨a, h⟩ i => h.symm ▸ rect_right e p a b' i)
      hb hbe (hk.mono ho) (fun x hx => hke x (ho hx))
      (vertex_mem ⟨false, rfl⟩) (vertex_mem ⟨true, rfl⟩)
  have hsum (a b' : Bool) :
      (∑ i, b i (rect e p a b' i) (t a b')) =
      (∑ i : Fin 2, b (e (.inl i)) (p (e (.inl (flip a i)))) (t a b')) +
      (∑ i : Fin 2, b (e (.inr i)) (p (e (.inr (flip b' i)))) (t a b')) := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [rect_left, rect_right]
  let z (a b' : Bool) := l (t a b') - ∑ i, b i (rect e p a b' i) (t a b')
  change z false false - z true false - z false true + z true true = 0
  dsimp only [z]
  simp only [hsum]
  simp only [Pi.add_apply] at hshift
  linear_combination hshift false false - hshift true false - hshift false true +
    hshift true true + hleft false - hleft true + hright false - hright true

def p0123 : P := 1
def p0132 : P := Equiv.swap 2 3
def p0213 : P := Equiv.swap 1 2
def p0231 : P := Equiv.swap 1 2 * Equiv.swap 2 3
def p0312 : P := Equiv.swap 1 3 * Equiv.swap 2 3
def p0321 : P := Equiv.swap 1 3
def p1023 : P := Equiv.swap 0 1
def p1032 : P := Equiv.swap 0 1 * Equiv.swap 2 3
def p1203 : P := Equiv.swap 0 1 * Equiv.swap 1 2
def p1230 : P := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
def p1302 : P := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3
def p1320 : P := Equiv.swap 0 1 * Equiv.swap 1 3
def p2013 : P := Equiv.swap 0 2 * Equiv.swap 1 2
def p2031 : P := Equiv.swap 0 2 * Equiv.swap 1 2 * Equiv.swap 2 3
def p2103 : P := Equiv.swap 0 2
def p2130 : P := Equiv.swap 0 2 * Equiv.swap 2 3
def p2301 : P := Equiv.swap 0 2 * Equiv.swap 1 3
def p2310 : P := Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 3
def p3012 : P := Equiv.swap 0 3 * Equiv.swap 1 3 * Equiv.swap 2 3
def p3021 : P := Equiv.swap 0 3 * Equiv.swap 1 3
def p3102 : P := Equiv.swap 0 3 * Equiv.swap 2 3
def p3120 : P := Equiv.swap 0 3
def p3201 : P := Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 2 3
def p3210 : P := Equiv.swap 0 3 * Equiv.swap 1 2

-- The nine rectangle identities give the alternating sum over permutations fixing the last index.
lemma six_vertices {z : P → ℂ}
    (h : ∀ (e : Split ≃ Fin 4) (p : P),
      z (rect e p false false) - z (rect e p true false) -
        z (rect e p false true) + z (rect e p true true) = 0) :
    z p0123 + z p1203 + z p2013 - z p1023 - z p0213 - z p2103 = 0 := by
  have h1 : z p0123 - z p1023 - z p0132 + z p1032 = 0 := by
    let e : Split ≃ Fin 4 := finSumFinEquiv.trans p0123
    have h₀ : rect e p0123 false false = p0123 := by
      ext i
      fin_cases i <;> decide
    have h₁ : rect e p0123 true false = p1023 := by
      ext i
      fin_cases i <;> decide
    have h₂ : rect e p0123 false true = p0132 := by
      ext i
      fin_cases i <;> decide
    have h₃ : rect e p0123 true true = p1032 := by
      ext i
      fin_cases i <;> decide
    simpa only [h₀, h₁, h₂, h₃] using h e p0123
  have h2 : z p0123 - z p2103 - z p0321 + z p2301 = 0 := by
    let e : Split ≃ Fin 4 := finSumFinEquiv.trans p0213
    have h₀ : rect e p0123 false false = p0123 := by
      ext i
      fin_cases i <;> decide
    have h₁ : rect e p0123 true false = p2103 := by
      ext i
      fin_cases i <;> decide
    have h₂ : rect e p0123 false true = p0321 := by
      ext i
      fin_cases i <;> decide
    have h₃ : rect e p0123 true true = p2301 := by
      ext i
      fin_cases i <;> decide
    simpa only [h₀, h₁, h₂, h₃] using h e p0123
  have h3 : z p0132 - z p2130 - z p0312 + z p2310 = 0 := by
    let e : Split ≃ Fin 4 := finSumFinEquiv.trans p0312
    have h₀ : rect e p0132 false false = p0132 := by
      ext i
      fin_cases i <;> decide
    have h₁ : rect e p0132 true false = p2130 := by
      ext i
      fin_cases i <;> decide
    have h₂ : rect e p0132 false true = p0312 := by
      ext i
      fin_cases i <;> decide
    have h₃ : rect e p0132 true true = p2310 := by
      ext i
      fin_cases i <;> decide
    simpa only [h₀, h₁, h₂, h₃] using h e p0132
  have h4 : z p0213 - z p2013 - z p0231 + z p2031 = 0 := by
    let e : Split ≃ Fin 4 := finSumFinEquiv.trans p0123
    have h₀ : rect e p0213 false false = p0213 := by
      ext i
      fin_cases i <;> decide
    have h₁ : rect e p0213 true false = p2013 := by
      ext i
      fin_cases i <;> decide
    have h₂ : rect e p0213 false true = p0231 := by
      ext i
      fin_cases i <;> decide
    have h₃ : rect e p0213 true true = p2031 := by
      ext i
      fin_cases i <;> decide
    simpa only [h₀, h₁, h₂, h₃] using h e p0213
  have h5 : z p0213 - z p1203 - z p0312 + z p1302 = 0 := by
    let e : Split ≃ Fin 4 := finSumFinEquiv.trans p0213
    have h₀ : rect e p0213 false false = p0213 := by
      ext i
      fin_cases i <;> decide
    have h₁ : rect e p0213 true false = p1203 := by
      ext i
      fin_cases i <;> decide
    have h₂ : rect e p0213 false true = p0312 := by
      ext i
      fin_cases i <;> decide
    have h₃ : rect e p0213 true true = p1302 := by
      ext i
      fin_cases i <;> decide
    simpa only [h₀, h₁, h₂, h₃] using h e p0213
  have h6 : z p0231 - z p1230 - z p0321 + z p1320 = 0 := by
    let e : Split ≃ Fin 4 := finSumFinEquiv.trans p0312
    have h₀ : rect e p0231 false false = p0231 := by
      ext i
      fin_cases i <;> decide
    have h₁ : rect e p0231 true false = p1230 := by
      ext i
      fin_cases i <;> decide
    have h₂ : rect e p0231 false true = p0321 := by
      ext i
      fin_cases i <;> decide
    have h₃ : rect e p0231 true true = p1320 := by
      ext i
      fin_cases i <;> decide
    simpa only [h₀, h₁, h₂, h₃] using h e p0231
  have h7 : z p1023 - z p2013 - z p1320 + z p2310 = 0 := by
    let e : Split ≃ Fin 4 := finSumFinEquiv.trans p0213
    have h₀ : rect e p1023 false false = p1023 := by
      ext i
      fin_cases i <;> decide
    have h₁ : rect e p1023 true false = p2013 := by
      ext i
      fin_cases i <;> decide
    have h₂ : rect e p1023 false true = p1320 := by
      ext i
      fin_cases i <;> decide
    have h₃ : rect e p1023 true true = p2310 := by
      ext i
      fin_cases i <;> decide
    simpa only [h₀, h₁, h₂, h₃] using h e p1023
  have h8 : z p1032 - z p2031 - z p1302 + z p2301 = 0 := by
    let e : Split ≃ Fin 4 := finSumFinEquiv.trans p0312
    have h₀ : rect e p1032 false false = p1032 := by
      ext i
      fin_cases i <;> decide
    have h₁ : rect e p1032 true false = p2031 := by
      ext i
      fin_cases i <;> decide
    have h₂ : rect e p1032 false true = p1302 := by
      ext i
      fin_cases i <;> decide
    have h₃ : rect e p1032 true true = p2301 := by
      ext i
      fin_cases i <;> decide
    simpa only [h₀, h₁, h₂, h₃] using h e p1032
  have h9 : z p1203 - z p2103 - z p1230 + z p2130 = 0 := by
    let e : Split ≃ Fin 4 := finSumFinEquiv.trans p0123
    have h₀ : rect e p1203 false false = p1203 := by
      ext i
      fin_cases i <;> decide
    have h₁ : rect e p1203 true false = p2103 := by
      ext i
      fin_cases i <;> decide
    have h₂ : rect e p1203 false true = p1230 := by
      ext i
      fin_cases i <;> decide
    have h₃ : rect e p1203 true true = p2130 := by
      ext i
      fin_cases i <;> decide
    simpa only [h₀, h₁, h₂, h₃] using h e p1203
  linear_combination (h1 + h2 + h3 - h4 - h5 - h6 - h7 - h8 + h9) / 2

lemma obstruction (f : V → M) (hfc : ContinuousOn f (stdSimplex ℝ P)) (hf : Admissible f) :
    False := by
  classical
  have hdet : ContinuousOn (fun t => (f t).det) (stdSimplex ℝ P) := by
    rw [continuousOn_iff_continuous_domRestrict] at hfc ⊢
    exact hfc.matrix_det
  obtain ⟨l, hl, hle⟩ := exists_log (convex_stdSimplex ℝ P)
    ⟨_, single_mem_stdSimplex ℝ (1 : P)⟩ hdet (fun t ht => (hf t ht).1)
  have hex (i j : Fin 4) : ∃ b : V → ℂ, ContinuousOn b (fixed i j) ∧
      ∀ t ∈ fixed i j, exp (b t) = f t i j := by
    have hs : (fixed i j).Nonempty := ⟨_, vertex_mem (Equiv.swap_apply_left i j)⟩
    have hc : ContinuousOn (fun t => f t i j) (fixed i j) :=
      (continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn (hfc.mono (face_simplex _)))
    exact exists_log (convex_face _) hs hc (fun _ ht => entry_ne_zero hf ht)
  choose b hb hbe using hex
  let z (σ : P) := l (vertex σ) - ∑ i, b i (σ i) (vertex σ)
  have hz (σ : P) : exp (z σ) = signC σ := by
    have hm (i : Fin 4) : vertex σ ∈ fixed i (σ i) := vertex_mem rfl
    have hn : (∏ i, f (vertex σ) i (σ i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => entry_ne_zero hf (hm i))
    change exp (l (vertex σ) - ∑ i, b i (σ i) (vertex σ)) = signC σ
    rw [exp_sub, hle (vertex σ) (single_mem_stdSimplex ℝ σ), det_vertex hf, exp_sum]
    simp_rw [hbe _ _ _ (hm _)]
    exact mul_div_cancel_right₀ _ hn
  have h := six_vertices (z := z) (rect_relation hf hfc hl hle hb hbe)
  have he := congrArg exp h
  simp only [exp_add, exp_sub, exp_zero, hz] at he
  norm_num [signC, p0123, p1203, p2013, p1023, p0213, p2103,
    Equiv.Perm.sign_swap', show (1 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 2 by decide] at he

end OMA.X_mo_215061

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215061.main) := by
  intro h
  obtain ⟨f, hc, hf⟩ := h 4
  exact OMA.X_mo_215061.obstruction f hc hf
