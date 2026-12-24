import OMAReductions.R_opg_the_additive_basis_conjecture_R2

-- Credit: @longvvy

/-!
Four bases over the field with three elements suffice.

We use the square-zero algebra of Yang Yu, *Note on the Additive Basis
Conjecture*, arXiv:2510.01300. We give a variant of the support induction:
a cancellation statement for the highest power of a space is paired with
a statement about division by a single form modulo other forms. A generic
hyperplane lets us pass between these statements without losing support.
-/

noncomputable section

namespace FourBases

open Finset Module
open scoped Classical

variable {I K : Type} [Field K]

def squares (I K : Type) [Field K] : Ideal (MvPolynomial I K) :=
  Ideal.span (Set.range fun i : I => (MvPolynomial.X i : MvPolynomial I K)^2)

abbrev R (I K : Type) [Field K] := MvPolynomial I K ⧸ squares I K

def red : MvPolynomial I K →ₐ[K] R I K := Ideal.Quotient.mkₐ K _

def X (i : I) : R I K := red (MvPolynomial.X i)

theorem xx (i : I) : (X i : R I K)^2 = 0 := by
  unfold X
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

section
variable [Fintype I]

def L : (I → K) →ₗ[K] R I K where
  toFun u := ∑ i, u i • X i
  map_add' u v := by simp [add_smul, sum_add_distrib]
  map_smul' c u := by simp [smul_sum, mul_smul]

theorem line (u : I → K) : L u = ∑ i, u i • X i := rfl

theorem single (x : I) : L (Pi.single x (1 : K)) = X x := by
  simp [line, Pi.single_apply, ite_smul]

end

/-- Homogeneous expressions. Integer indices make negative degrees zero. -/
inductive H : ℤ → R I K → Prop
  | zero (k) : H k 0
  | one : H 0 1
  | var (i : I) : H 1 (X i)
  | add {k f g} : H k f → H k g → H k (f + g)
  | scale {k f} (c : K) : H k f → H k (c • f)
  | mul {k l f g} : H k f → H l g → H (k+l) (f*g)

variable {k l : ℤ} {f g : R I K}

theorem H.neg (h : H k f) : H k (-f) := by simpa using h.scale (-1 : K)

theorem H.sub (hf : H k f) (hg : H k g) : H k (f-g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem H.cast (h : H k f) (e : k = l) : H l f := e ▸ h

theorem H.neg_degree (h : H k f) (hk : k < 0) : f = 0 := by
  induction h with
  | zero => rfl
  | one | var => omega
  | add _ _ a b => rw [a hk, b hk, add_zero]
  | scale _ _ a => rw [a hk, smul_zero]
  | @mul k l f g _ _ a b =>
    by_cases h : k < 0
    · rw [a h, zero_mul]
    · rw [b (by omega), mul_zero]

variable [Fintype I]

theorem hl (u : I → K) : H 1 (L u) := by
  rw [line]
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero _
  | @insert i s hi ih => rw [sum_insert hi]; exact .add (.scale _ (.var _)) ih

theorem hsq (u : I → K) : H 2 (L u ^ 2) := by
  rw [sq]
  exact (hl u).mul (hl u)

section
omit [Fintype I]

def splitMap (x : I) : R I K →ₐ[K] TrivSqZeroExt (R I K) (R I K) :=
  Ideal.Quotient.liftₐ (squares I K) (MvPolynomial.aeval (R := K) fun i =>
    if i = x then TrivSqZeroExt.inr (1 : R I K) else TrivSqZeroExt.inl (X i : R I K)) (by
      intro a ha
      suffices squares I K ≤ RingHom.ker (MvPolynomial.aeval (R := K) fun i =>
          if i = x then TrivSqZeroExt.inr (1 : R I K) else
            TrivSqZeroExt.inl (X i : R I K)).toRingHom from this ha
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe]
      simp only [AlgHom.coe_toRingHom, map_pow, MvPolynomial.aeval_X]
      split
      · rw [sq, TrivSqZeroExt.inr_mul_inr]
      · rw [TrivSqZeroExt.inl_pow, xx, TrivSqZeroExt.inl_zero])

def E (x : I) (f : R I K) := (splitMap x f).fst
def D (x : I) (f : R I K) := (splitMap x f).snd

variable (x : I)

@[simp] theorem E_add : E x (f+g) = E x f + E x g := by simp [E]
@[simp] theorem D_add : D x (f+g) = D x f + D x g := by simp [D]
@[simp] theorem E_scale (c : K) : E x (c • f) = c • E x f := by simp [E]
@[simp] theorem D_scale (c : K) : D x (c • f) = c • D x f := by simp [D]
@[simp] theorem E_mul : E x (f*g) = E x f * E x g := by simp [E]
@[simp] theorem D_mul : D x (f*g) = E x f * D x g + D x f * E x g := by
  simp [E, D, TrivSqZeroExt.snd_mul, MulOpposite.smul_eq_mul_unop]
@[simp] theorem E_zero : E x (0 : R I K) = 0 := by simp [E]
@[simp] theorem D_zero : D x (0 : R I K) = 0 := by simp [D]
@[simp] theorem E_X (i : I) : E x (X i : R I K) = if i = x then 0 else X i := by
  change (MvPolynomial.aeval (R := K) (fun j =>
    if j = x then TrivSqZeroExt.inr (1 : R I K) else
      TrivSqZeroExt.inl (X j : R I K)) (MvPolynomial.X i)).fst = _
  rw [MvPolynomial.aeval_X]; split <;> rfl
@[simp] theorem D_X (i : I) : D x (X i : R I K) = if i = x then 1 else 0 := by
  change (MvPolynomial.aeval (R := K) (fun j =>
    if j = x then TrivSqZeroExt.inr (1 : R I K) else
      TrivSqZeroExt.inl (X j : R I K)) (MvPolynomial.X i)).snd = _
  rw [MvPolynomial.aeval_X]; split <;> rfl

theorem components (hf : H k f) :
    H k (E x f) ∧ H (k-1) (D x f) ∧
    E x f + D x f * X x = f ∧ D x (D x f) = 0 ∧ D x (E x f) = 0 := by
  induction hf with
  | zero => simp [H.zero]
  | one =>
    have h : E x (1 : R I K) = 1 := by simp [E]
    have d : D x (1 : R I K) = 0 := by simp [D]
    simp [h,d,H.one,H.zero]
  | var i =>
    by_cases e : i = x
    · subst i; simp [H.zero, H.one, show D x (1 : R I K) = 0 by simp [D]]
    · simp [e, H.var, H.zero]
  | add _ _ a b =>
    simp only [E_add,D_add]
    refine ⟨a.1.add b.1, a.2.1.add b.2.1, ?_, by simp [a.2.2.2.1,b.2.2.2.1],
      by simp [a.2.2.2.2,b.2.2.2.2]⟩
    linear_combination a.2.2.1 + b.2.2.1
  | scale c _ a =>
    simp only [E_scale,D_scale]
    exact ⟨a.1.scale c,a.2.1.scale c, by rw [smul_mul_assoc, ← smul_add, a.2.2.1],
      by rw [a.2.2.2.1,smul_zero],by rw [a.2.2.2.2,smul_zero]⟩
  | @mul k l f g hf hg a b =>
    simp only [E_mul,D_mul,D_add]
    refine ⟨a.1.mul b.1, .add ((a.1.mul b.2.1).cast (by omega))
      ((a.2.1.mul b.1).cast (by omega)), ?_,
      by simp [a.2.2.2.1,a.2.2.2.2,b.2.2.2.1,b.2.2.2.2],
      by simp [a.2.2.2.2,b.2.2.2.2]⟩
    calc
      _ = (E x f + D x f * X x) * (E x g + D x g * X x) := by
        linear_combination -D x f * D x g * xx (K := K) x
      _ = _ := by rw [a.2.2.1,b.2.2.1]

end

variable {x : I} {U W : Submodule K (I → K)} {u v : I → K}

omit [Fintype I] in
theorem recover (hf : H k f) (h : D x f = 0) : E x f = f := by
  simpa [h] using (components x hf).2.2.1

theorem dl (u : I → K) (x : I) : D x (L u) = u x • (1 : R I K) := by
  simp [line,D,TrivSqZeroExt.snd_sum, show ∀ i, (splitMap x (X i : R I K)).snd =
    if i = x then 1 else 0 from D_X x, smul_ite]

theorem off (h : u x = 0) : D x (L u) = 0 := by rw [dl,h,zero_smul]

/-- Degree k part of the ideal of a space of linear forms. -/
inductive Part (W : Submodule K (I → K)) (k : ℤ) : R I K → Prop
  | zero : Part W k 0
  | add {f g : R I K} : Part W k f → Part W k g → Part W k (f + g)
  | term {a : R I K} {u : I → K} : H (k-1) a → u ∈ W → Part W k (a * L u)

theorem Part.cast (h : Part W k f) (e : k = l) : Part W l f := e ▸ h

theorem Part.mono (h : Part W k f) (le : W ≤ U) : Part U k f := by
  induction h with
  | zero => exact .zero
  | add _ _ a b => exact .add a b
  | term a b => exact .term a (le b)

theorem Part.neg (h : Part W k f) : Part W k (-f) := by
  induction h with
  | zero => rw [neg_zero]; exact .zero
  | add _ _ a b => rw [neg_add]; exact .add a b
  | @term z u a b =>
    rw [show -(z * L u) = (-z) * L u by ring]
    exact .term a.neg b

theorem Part.sub (h : Part W k f) (hg : Part W k g) : Part W k (f-g) := by
  rw [sub_eq_add_neg]; exact h.add hg.neg

theorem Part.mul (h : Part W k f) (hg : H l g) : Part W (k+l) (f*g) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ a b => rw [add_mul]; exact .add a b
  | term a b => rw [mul_right_comm]; exact .term ((a.mul hg).cast (by omega)) b

theorem Part.low (h : Part W k f) (hk : k ≤ 0) : f = 0 := by
  induction h with
  | zero => rfl
  | add _ _ a b => rw [a,b,add_zero]
  | term a _ => rw [a.neg_degree (by omega),zero_mul]

theorem Part.bot (h : Part (⊥ : Submodule K (I → K)) k f) : f = 0 := by
  induction h with
  | zero => rfl
  | add _ _ a b => rw [a,b,add_zero]
  | @term a u ha b => simp only [Submodule.mem_bot] at b; rw [b,map_zero,mul_zero]

section
omit [Fintype I]

def adj (W : Submodule K (I → K)) (u : I → K) := W ⊔ K ∙ u

theorem adj_mem : u ∈ adj W u := (show K ∙ u ≤ adj W u from le_sup_right) (Submodule.mem_span_singleton_self u)

theorem left_le : W ≤ adj W u := le_sup_left

theorem adj_le (h : W ≤ U) (hu : u ∈ U) : adj W u ≤ U :=
  sup_le h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))

theorem peel (h : v ∈ adj W u) : ∃ w ∈ W, ∃ c : K, w + c • u = v := by
  obtain ⟨w,hw,z,hz,e⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨w,hw,c,e⟩

end

theorem Part.split (h : Part (adj W u) k f) :
    ∃ a, H (k-1) a ∧ Part W k (f - a * L u) := by
  induction h with
  | zero => exact ⟨0,.zero _,by rw [zero_mul,sub_zero]; exact .zero⟩
  | add _ _ a b =>
    obtain ⟨p,hp,p'⟩ := a
    obtain ⟨q,hq,q'⟩ := b
    exact ⟨p+q,hp.add hq, by rw [add_mul,add_sub_add_comm]; exact p'.add q'⟩
  | @term a v ha hv =>
    obtain ⟨w,hw,c,rfl⟩ := peel hv
    exact ⟨c • a, ha.scale c, by
      rw [map_add,map_smul,mul_add,mul_smul_comm,smul_mul_assoc,add_sub_cancel_right]
      exact .term ha hw⟩

/-- A subspace of dimension r needs at least 4(r-1)+m coordinates. -/
def Cover (U : Submodule K (I → K)) (m : ℤ) : Prop :=
  ∀ (V : Submodule K (I → K)), V ≤ U → V ≠ ⊥ → ∀ S : Finset I,
    (∀ v ∈ V, ∀ i, i ∉ S → v i = 0) →
    4 * (finrank K V : ℤ) + m ≤ (S.card : ℤ) + 4

variable {m : ℤ}

omit [Fintype I] in
theorem Cover.sub (h : Cover U m) (hw : W ≤ U) : Cover W m :=
  fun V e => h V (e.trans hw)

theorem rank_adj (h : u ∉ W) : finrank K (adj W u) = finrank K W + 1 :=
  Submodule.finrank_sup_span_singleton h

omit [Fintype I] in
theorem row_ne (h : u ∉ W) : u ≠ 0 := by
  rintro rfl; exact h (W.zero_mem)

omit [Fintype I] in
theorem pivot (φ : (I → K) →ₗ[K] K) (hv : v ∈ U) (hn : φ v ≠ 0) :
    ∃ u ∈ U, φ u = 1 ∧ u ∉ U ⊓ LinearMap.ker φ ∧
      U = adj (U ⊓ LinearMap.ker φ) u := by
  let u := (φ v)⁻¹ • v
  have hu : u ∈ U := U.smul_mem _ hv
  have he : φ u = 1 := by simp [u,hn]
  refine ⟨u,hu,he,fun h => one_ne_zero (he.symm.trans (LinearMap.mem_ker.mp h.2)),
    le_antisymm ?_ (adj_le inf_le_left hu)⟩
  intro z hz
  have hw : z - φ z • u ∈ U ⊓ LinearMap.ker φ :=
    ⟨U.sub_mem hz (U.smul_mem _ hu), LinearMap.mem_ker.mpr (by simp [he])⟩
  exact Submodule.mem_sup.mpr ⟨_,hw,_,Submodule.mem_span_singleton.mpr ⟨φ z,rfl⟩,
    sub_add_cancel _ _⟩

theorem choose_coord (h : U ≠ ⊥) :
    ∃ (x : I) (W : Submodule K (I → K)) (u : I → K),
      (∀ w ∈ W, w x = 0) ∧ u x = 1 ∧ u ∉ W ∧ U = adj W u := by
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨x,hx⟩ : ∃ i, v i ≠ 0 := by
    by_contra! he; exact hne (funext he)
  obtain ⟨u,_,hu,hn,e⟩ := pivot (LinearMap.proj x) hv hx
  exact ⟨x,U ⊓ LinearMap.ker (LinearMap.proj x),u,fun _ hw => LinearMap.mem_ker.mp hw.2,hu,hn,e⟩

/-- Choose one functional nonzero on each member of a finite family. -/
theorem avoid [Infinite K] (s : Finset (I → K)) (hs : (0 : I → K) ∉ s) :
    ∃ φ : (I → K) →ₗ[K] K, ∀ v ∈ s, φ v ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert v s hv ih =>
    simp only [mem_insert,not_or] at hs
    obtain ⟨φ,hφ⟩ := ih hs.2
    obtain ⟨x,hx⟩ : ∃ i, v i ≠ 0 := by
      by_contra! he; exact hs.1 (funext he).symm
    obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset
      ((insert v s).image fun z => -φ z / z x)
    refine ⟨φ + a • LinearMap.proj x,fun z hz he => ?_⟩
    change φ z + a * z x = 0 at he
    by_cases h : z x = 0
    · rw [h,mul_zero,add_zero] at he
      rcases mem_insert.mp hz with rfl | hz
      · exact hx h
      · exact hφ z hz he
    · exact ha (mem_image.mpr ⟨z,hz, (div_eq_iff h).mpr (by linear_combination -he)⟩)

theorem generic [Infinite K] (h : Cover U m) (hu : U ≠ ⊥) :
    ∃ W u, u ∉ W ∧ U = adj W u ∧ Cover W (m+4) := by
  let box (s : Finset I) : Submodule K (I → K) :=
    { carrier := {v | v ∈ U ∧ ∀ i, i ∉ s → v i = 0}
      zero_mem' := ⟨U.zero_mem, by simp⟩
      add_mem' := fun ha hb => ⟨U.add_mem ha.1 hb.1,fun i hi => by simp [ha.2 i hi,hb.2 i hi]⟩
      smul_mem' := fun c _ ha => ⟨U.smul_mem _ ha.1,fun i hi => by simp [ha.2 i hi]⟩ }
  have pick (s : Finset I) : ∃ z ∈ box s, box s ≠ ⊥ → z ≠ 0 := by
    by_cases hb : box s = ⊥
    · exact ⟨0,(box s).zero_mem,by simp [hb]⟩
    obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    exact ⟨v,hv,fun _ => hne⟩
  choose z hz hn using pick
  obtain ⟨φ,hφ⟩ := avoid ((univ.image z).erase 0) (notMem_erase _ _)
  have hit (s : Finset I) (hb : box s ≠ ⊥) : φ (z s) ≠ 0 :=
    hφ _ (mem_erase.mpr ⟨hn s hb,mem_image_of_mem _ (mem_univ _)⟩)
  have bu : box univ = U := by ext; simp [box]
  obtain ⟨u,_,_,nu,e⟩ := pivot φ (show z univ ∈ U from (hz _).1)
    (hit univ (by rwa [bu]))
  refine ⟨_,u,nu,e,?_⟩
  intro V hv nv S hs
  have le : V ≤ box S := fun v h => ⟨(hv h).1,hs v h⟩
  have ne : box S ≠ ⊥ := ne_bot_of_le_ne_bot nv le
  have lt : V < box S := lt_of_le_not_ge le fun h' =>
    hit S ne (LinearMap.mem_ker.mp (hv (h' (hz S))).2)
  have hr := Submodule.finrank_lt_finrank_of_lt lt
  have hb := h (box S) (fun _ hv => hv.1) ne S (fun _ hv => hv.2)
  omega

theorem preimage_rank (T : (I → K) →ₗ[K] (I → K)) {V : Submodule K (I → K)}
    (h : V ≤ U.map T) : finrank K V ≤ finrank K (U ⊓ V.comap T : Submodule K (I → K)) := by
  have e : (U ⊓ V.comap T : Submodule K (I → K)).map T = V := by
    apply le_antisymm
    · rintro _ ⟨v,hv,rfl⟩; exact hv.2
    · intro v hv
      obtain ⟨w,hw,rfl⟩ := h hv
      exact ⟨w,⟨hw,hv⟩,rfl⟩
  have he := Submodule.finrank_map_le T (U ⊓ V.comap T)
  rwa [e] at he

def erase (x : I) : (I → K) →ₗ[K] (I → K) where
  toFun v i := if i = x then 0 else v i
  map_add' a b := by ext i; by_cases h : i = x <;> simp [h]
  map_smul' c a := by ext i; by_cases h : i = x <;> simp [h]

omit [Fintype I] in
theorem erase_self (hx : u x = 0) : erase x u = u := by
  ext i; by_cases e : i = x <;> simp [erase,e,hx]

omit [Fintype I] in
theorem erase_plus (hx : u x = 1) : erase x u + Pi.single x 1 = u := by
  ext i; by_cases e : i = x <;> simp [erase,e,hx]

theorem proj_cover (h : Cover U m) (x : I) : Cover (U.map (erase x)) (m-1) := by
  intro V hv nv S hs
  have hr := preimage_rank _ hv
  let B := U ⊓ V.comap (erase x)
  have bn : B ≠ ⊥ := by
    obtain ⟨v,hv',vn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nv
    obtain ⟨z,hz,rfl⟩ := hv hv'
    exact fun e => vn (by rw [show z = 0 from (e ▸ (show z ∈ B from ⟨hz,hv'⟩) : z ∈ (⊥ : Submodule K (I → K))),map_zero])
  have hh := h B inf_le_left bn (insert x S) (by
    intro z hz i hi
    simp only [mem_insert,not_or] at hi
    simpa [erase,hi.1] using hs _ (show erase x z ∈ V from hz.2) i hi.2)
  have sz := card_insert_le x S
  unfold B at hh
  omega

omit [Fintype I] in
theorem erase_out (_hw : ∀ w ∈ W, w x = 0) (hx : u x = 1)
    (h : Cover (adj W u) m) (hm : 2 ≤ m) : erase x u ∉ W := by
  intro he
  have hh : Pi.single x (1 : K) ∈ adj W u := by
    have := (adj W u).sub_mem adj_mem (left_le he)
    rw [eq_sub_of_add_eq' (erase_plus hx)]
    exact this
  let B := K ∙ (Pi.single x (1 : K) : I → K)
  have nz : (Pi.single x (1 : K) : I → K) ≠ 0 := fun e => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun e x)
  have hn : B ≠ ⊥ := by
    intro e
    have hb : Pi.single x (1 : K) ∈ B := Submodule.mem_span_singleton_self _
    exact nz (show _ = 0 from (e ▸ hb : Pi.single x (1 : K) ∈ (⊥ : Submodule K (I → K))))
  have b := h B (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hh)) hn {x} (by
    intro z hz i hi
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    simp [show i ≠ x by simpa using hi])
  rw [card_singleton,show finrank K B = 1 from finrank_span_singleton nz] at b
  omega

/-- Annihilation by all products of n given linear forms. -/
def Kill (U : Submodule K (I → K)) : ℕ → R I K → Prop
  | 0, a => a = 0
  | n+1, a => ∀ v ∈ U, Kill U n (a * L v)

variable {n : ℕ}

theorem Kill.zero : Kill W n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Kill]; intros; rw [zero_mul]; exact ih

theorem Kill.add (a : Kill W n f) (b : Kill W n g) : Kill W n (f+g) := by
  induction n generalizing f g with
  | zero => simp [Kill] at *; simp [a,b]
  | succ n ih =>
    rw [Kill] at a b ⊢
    intro v hv
    rw [add_mul]
    exact ih (a v hv) (b v hv)

theorem Kill.scale (a : Kill W n f) (c : K) : Kill W n (c • f) := by
  induction n generalizing f with
  | zero => simp [Kill] at *; simp [a]
  | succ n ih =>
    rw [Kill] at a ⊢
    intro v hv; rw [smul_mul_assoc]; exact ih (a v hv)

theorem Kill.mul (a : Kill W n f) (g : R I K) : Kill W n (f*g) := by
  induction n generalizing f with
  | zero => simp [Kill] at *; simp [a]
  | succ n ih =>
    rw [Kill] at a ⊢
    intro v hv; rw [mul_right_comm]; exact ih (a v hv)

theorem Kill.succ (a : Kill W n f) : Kill W (n+1) f := by
  rw [Kill]; exact fun _ _ => a.mul _

theorem lift_kill (h : ∀ j ≤ n, Kill W (n-j) (f * L u ^ j)) :
    Kill (adj W u) n f := by
  induction n generalizing f with
  | zero => simpa [Kill] using h 0 le_rfl
  | succ n ih =>
    rw [Kill]
    intro v hv
    obtain ⟨w,hw,c,rfl⟩ := peel hv
    rw [map_add,map_smul,mul_add,mul_smul_comm]
    apply Kill.add
    · apply ih
      intro j hj
      have a := h j (by omega)
      rw [show n+1-j = n-j+1 by omega,Kill] at a
      rw [mul_right_comm]; exact a w hw
    · apply Kill.scale
      apply ih
      intro j hj
      rw [mul_assoc,← pow_succ']
      simpa using h (j+1) (by omega)

variable [CharP K 3]

theorem cube (u : I → K) : L u ^ 3 = 0 := by
  have ht : (3 : R I K) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap K (R I K)) (show (3 : K) = 0 by
      simpa using CharP.cast_eq_zero K 3)
  rw [line]
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have add_cube (a b : R I K) : (a+b)^3=a^3+b^3+3*a*b*(a+b) := by ring
    have a : (u i • (X i : R I K))^2 = 0 := by
      rw [sq,smul_mul_assoc,mul_smul_comm,← sq,xx,smul_zero,smul_zero]
    rw [sum_insert hi,add_cube,ih,ht,pow_succ _ 2,a]
    ring

theorem kill_more (hj : 3 ≤ n) (u : I → K) : L u ^ n = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add,cube,zero_mul]

theorem nil (W : Submodule K (I → K)) (f : R I K) :
    Kill W (2 * finrank K W + 1) f := by
  by_cases hz : W = ⊥
  · subst W
    rw [Kill]
    intro u hu; rw [show u = 0 from hu,map_zero,mul_zero]; exact Kill.zero
  obtain ⟨x,V,u,_,_,hu,rfl⟩ := choose_coord hz
  have hr := rank_adj hu
  rw [hr]
  apply lift_kill
  intro j hj
  by_cases e : 3 ≤ j
  · rw [kill_more e, mul_zero]; exact Kill.zero
  have a := nil V (f * L u ^ j)
  rw [Nat.mul_add,Nat.mul_one]
  interval_cases j
  · exact a.succ.succ
  · exact a.succ
  · exact a
termination_by finrank K W
decreasing_by subst W; rw [hr]; omega

def Gone (W : Submodule K (I → K)) (f : R I K) := Kill W (2 * finrank K W) f

theorem Part.gone (h : Part W k f) : Gone W f := by
  induction h with
  | zero => exact Kill.zero
  | add _ _ a b => exact Kill.add a b
  | @term a v ha hv =>
    have h' := nil W a
    rw [Kill] at h'
    exact h' v hv

theorem gone_adj (hu : u ∉ W) (h : Gone W (f * L u ^ 2)) :
    Gone (adj W u) f := by
  unfold Gone at *
  rw [rank_adj hu]
  apply lift_kill
  intro j hj
  by_cases e : 3 ≤ j
  · rw [kill_more e,mul_zero]; exact Kill.zero
  interval_cases j
  · rw [Nat.mul_add]; exact (nil W _).succ
  · rw [Nat.mul_add]; exact nil W _
  · rw [Nat.mul_add]; exact h

omit [CharP K 3] in
theorem Gone.down (hu : u ∉ W) (h : Gone (adj W u) f) : Gone W (f * L u ^ 2) := by
  unfold Gone at *
  rw [rank_adj hu,Nat.mul_add,Nat.mul_one,Kill] at h
  have hh := h u adj_mem
  rw [Kill] at hh
  have mono {n : ℕ} {a : R I K} (ha : Kill (adj W u) n a) : Kill W n a := by
    induction n generalizing a with
    | zero => exact ha
    | succ n ih =>
      rw [Kill] at ha ⊢
      exact fun v hv => ih (ha v (left_le hv))
  rw [sq,← mul_assoc]
  exact mono (hh u adj_mem)

section
omit [CharP K 3]

omit [Fintype I] in
theorem erase_adj (hw : ∀ w ∈ W, w x = 0) (v : I → K) :
    adj W (erase x v) ≤ (adj W v).map (erase x) :=
  adj_le (fun w h => ⟨w,left_le h,erase_self (hw w h)⟩) ⟨v,adj_mem,rfl⟩

theorem eform (hv : v x = 1) : E x (L v) = L (erase x v) := by
  have he := components x (hl v)
  have e := congrArg L (erase_plus hv)
  rw [map_add,single] at e
  have a := he.2.2.1
  rw [dl,hv,one_smul,one_mul] at a
  exact add_right_cancel (a.trans e.symm)

def remX (x : I) (v : I → K) (f : R I K) := E x f - D x f * L (erase x v)

theorem rem_deg (hf : H k f) (x : I) (v : I → K) : H k (remX x v f) := by
  obtain ⟨a,b,_⟩ := components x hf
  exact a.sub ((b.mul (hl _)).cast (by omega))

theorem rem_eq (hf : H k f) (hv : v x = 1) :
    f - remX x v f = D x f * L v := by
  have e := congrArg L (erase_plus hv)
  rw [map_add,single] at e
  unfold remX
  rw [← e]
  linear_combination -(components x hf).2.2.1

theorem rem_mul (x : I) (v : I → K) (hg : H l g) (h : D x g = 0) :
    remX x v (f*g) = remX x v f * g := by
  unfold remX
  rw [D_mul,E_mul,recover hg h,h]
  ring

theorem rem_add (x : I) (v : I → K) :
    remX x v (f+g) = remX x v f + remX x v g := by
  unfold remX; rw [D_add,E_add]; ring

theorem rem_part (hw : ∀ w ∈ W, w x = 0) (hv : v x = 1)
    (hp : Part (adj W v) k f) :
    ∃ a, H (k-2) a ∧ Part W k (remX x v f - a * L (erase x v)^2) := by
  obtain ⟨b,hb,h⟩ := hp.split
  have h' (g : R I K) (hg : Part W k g) : Part W k (remX x v g) := by
    induction hg with
    | zero => simp [remX,Part.zero]
    | add _ _ a b => rw [rem_add]; exact a.add b
    | @term a u ha hu =>
      rw [rem_mul x v (hl u) (off (hw _ hu))]
      exact .term (rem_deg ha _ _) hu
  refine ⟨-D x b, ((components x hb).2.1.neg).cast (by omega),?_⟩
  have e : remX x v (b * L v) = -D x b * L (erase x v)^2 := by
    unfold remX
    rw [E_mul,D_mul,eform hv,dl,hv,one_smul]
    ring
  have hr := rem_add (f := f - b*L v) (g := b*L v) x v
  rw [sub_add_cancel,e] at hr
  rw [hr,add_sub_cancel_right]
  exact h' _ h

theorem part_times (a : H k f) (hu : u ∈ W) : Part W (k+1) (f*L u) :=
  .term (a.cast (by omega)) hu

theorem Part.diff (h : Part W k (f-g)) (b : Part W k g) : Part W k f := by
  simpa using h.add b

omit [Fintype I] in
theorem shift_in (hv : v ∈ W) (u : I → K) (c : K) :
    adj W (u - c • v) = adj W u := by
  apply le_antisymm
  · exact adj_le left_le ((adj W u).sub_mem adj_mem (left_le (W.smul_mem _ hv)))
  · apply adj_le left_le
    simpa using (adj W (u - c • v)).add_mem adj_mem (left_le (W.smul_mem c hv))

theorem shift_sq (hf : H k f) (hv : v ∈ W) (u : I → K) (c : K) :
    Part W (k+2) (f * L (u - c • v)^2 - f * L u^2) := by
  have a := part_times ((hf.mul ((hl (u - c • v)).add (hl u))).scale (-c)) hv
  rw [show f * L (u - c • v)^2 - f * L u^2 =
    (-c) • (f * (L (u - c • v) + L u)) * L v by
      have e (a : K) (b : R I K) : a • b = (a • (1 : R I K)) * b := by
        rw [smul_mul_assoc,one_mul]
      rw [map_sub,map_smul,e c (L v),e (-c),neg_smul]; ring]
  exact a.cast (by omega)

theorem shift_one (hf : H k f) (hv : v ∈ W) (u : I → K) (c : K) :
    Part W (k+1) (f * L (u - c • v) - f * L u) := by
  rw [map_sub,map_smul,mul_sub,sub_right_comm,sub_self,zero_sub,mul_smul_comm,← smul_mul_assoc]
  exact (part_times (hf.scale c) hv).neg

/-- The three cancellation statements, ordered within a fixed rank and degree
as first power, second power, then top power. -/
def First (W : Submodule K (I → K)) (u : I → K) (k : ℤ) : Prop :=
  ∀ f, H k f → Part W (k+1) (f * L u) →
    ∃ a, H (k-2) a ∧ Part W k (f - a * L u^2)

def Second (W : Submodule K (I → K)) (u : I → K) (k : ℤ) : Prop :=
  ∀ f, H k f → Part W (k+2) (f * L u^2) →
    ∃ a, H (k-1) a ∧ Part W k (f - a * L u)

def Top (U : Submodule K (I → K)) (k : ℤ) : Prop :=
  ∀ f, H k f → Gone U f → Part U k f

theorem first_shift (hv : v ∈ W) (c : K) (h : First W (u - c • v) k) : First W u k := by
  intro f hf hp
  obtain ⟨a,ha,h'⟩ := h f hf ((shift_one hf hv u c).diff hp)
  refine ⟨a,ha,?_⟩
  have he := h'.add ((shift_sq ha hv u c).cast (show k-2+2=k by omega))
  rwa [sub_add_sub_cancel] at he

theorem second_shift (hv : v ∈ W) (c : K) (h : Second W (u - c • v) k) : Second W u k := by
  intro f hf hp
  obtain ⟨a,ha,h'⟩ := h f hf ((shift_sq hf hv u c).diff hp)
  refine ⟨a,ha,?_⟩
  have he := h'.add ((shift_one ha hv u c).cast (show k-1+1=k by omega))
  rwa [sub_add_sub_cancel] at he

end

section
omit [CharP K 3]

theorem First.scale {c : K} (a : First W (c • u) k) : First W u k := by
  intro f hf hp
  have hs : Part W (k+1) (f * L (c • u)) := by
    have e := (hp.mul (H.one.scale c)).cast (show k+1+0=k+1 by omega)
    simpa only [map_smul,mul_smul_comm,mul_one] using e
  obtain ⟨b,hb,he⟩ := a f hf hs
  refine ⟨c • c • b,(hb.scale c).scale c,?_⟩
  simpa only [map_smul,sq,smul_mul_assoc,mul_smul_comm] using he

theorem Second.scale {c : K} (a : Second W (c • u) k) : Second W u k := by
  intro f hf hp
  have hs : Part W (k+2) (f * L (c • u)^2) := by
    have e := (hp.mul ((H.one.scale c).scale c)).cast (show k+2+0=k+2 by omega)
    simpa only [map_smul,sq,smul_mul_assoc,mul_smul_comm,mul_one] using e
  obtain ⟨b,hb,he⟩ := a f hf hs
  refine ⟨c • b,hb.scale c,?_⟩
  simpa only [map_smul,smul_mul_assoc,mul_smul_comm] using he

theorem norm_row (hu : u ∉ W) : ∃ (x : I) (c : K), (c • u) x = 1 ∧ adj W (c • u) = adj W u := by
  obtain ⟨x,hx⟩ : ∃ x, u x ≠ 0 := by
    by_contra! e; exact row_ne hu (funext e)
  refine ⟨x,(u x)⁻¹,by simp [hx],le_antisymm
    (adj_le left_le ((adj W u).smul_mem _ adj_mem)) (adj_le left_le ?_)⟩
  simpa [smul_smul,hx] using (adj W ((u x)⁻¹ • u)).smul_mem (u x) adj_mem

theorem square_lift (hx : u x = 1) :
    L (erase x u)^2 = (L (erase x u) - X x) * L u := by
  have e := congrArg L (erase_plus hx)
  rw [map_add,single] at e
  rw [← e]
  linear_combination xx (K := K) x

end

omit [Fintype I] in
theorem three : (3 : R I K) = 0 := by
  simpa only [map_ofNat,map_zero] using congrArg (algebraMap K (R I K))
    (show (3 : K) = 0 by simpa using CharP.cast_eq_zero K 3)

theorem first_base (hx : u x = 1) (ht : 1 ≤ k → Top (adj ⊥ (erase x u)) (k-1) ∧
      erase x u ∉ (⊥ : Submodule K (I → K))) : First ⊥ u k := by
  intro f hf hp
  obtain ⟨_,hd,ef,_⟩ := components x hf
  have a := congrArg (E x) hp.bot
  rw [E_mul,eform hx,E_zero] at a
  have b := congrArg (D x) hp.bot
  rw [D_mul,dl,hx,one_smul,mul_one,eform hx,D_zero] at b
  have z : D x f * L (erase x u)^2 = 0 := by
    linear_combination L (erase x u) * b - a
  by_cases hk : 1 ≤ k
  case neg =>
    have ds := hd.neg_degree (by omega)
    rw [ds,zero_mul,add_zero] at ef b
    rw [← ef,b]
    exact ⟨0,.zero _,by rw [zero_mul,sub_zero]; exact .zero⟩
  obtain ⟨hT,hn⟩ := ht hk
  have hgo : Gone (adj ⊥ (erase x u)) (D x f) := by
    apply gone_adj hn
    rw [z]; exact Kill.zero
  obtain ⟨q,hq,h⟩ := (hT _ hd hgo).split
  have d := sub_eq_zero.mp h.bot
  refine ⟨-q,hq.neg.cast (by omega),?_⟩
  have e := congrArg L (erase_plus hx)
  rw [map_add,single] at e
  rw [show f - -q * L u ^ 2 = 0 by
    rw [← e]
    linear_combination -ef + b + (X x - L (erase x u)) * d +
      q * xx (K := K) x + q * X x * L (erase x u) * three (I := I) (K := K)]
  exact .zero

theorem second_base (hx : u x = 1) (ht : First ⊥ (erase x u) k) : Second ⊥ u k := by
  intro f hf hp
  have b := congrArg (D x) hp.bot
  rw [sq,D_mul,D_mul,E_mul,dl,hx,one_smul,eform hx,D_zero] at b
  have z : remX x u f * L (erase x u) = 0 := by
    unfold remX
    linear_combination -b + E x f * L (erase x u) * three (I := I) (K := K)
  obtain ⟨a,ha,h⟩ := ht _ (rem_deg hf x u) (by rw [z]; exact .zero)
  refine ⟨D x f + a * (L (erase x u) - X x),
    (components x hf).2.1.add ((ha.mul ((hl _).sub (.var _))).cast (by omega)),?_⟩
  rw [show f - (D x f + a * (L (erase x u) - X x)) * L u = 0 by
    linear_combination rem_eq hf hx + h.bot + a * square_lift hx]
  exact .zero

/-- Delete a pivot in the space of relations. The coefficient of its square
has degree one lower, so top-power cancellation applies after projection. -/
theorem first_step (hw : ∀ w ∈ W, w x = 0) (hx : v x = 1) (hu : u x = 0)
    (nu : u ∉ W)
    (ht : 1 ≤ k → erase x v ∉ adj W u ∧ Top (adj (adj W u) (erase x v)) (k-1)) (ih : First W u k) :
    First (adj W v) u k := by
  intro f hf hp
  let t := erase x v
  let r := remX x v f
  have hr := rem_deg hf x v
  obtain ⟨a,ha,p⟩ := rem_part hw hx hp
  rw [rem_mul x v (hl u) (off hu)] at p
  have ha' := ha.cast (show k+1-2=k-1 by omega)
  have z : Part W (k+3) (a * L t^2 * L u^2) := by
    have z := (p.mul (hsq u)).neg
    rw [sub_mul,mul_assoc,← pow_succ',cube,mul_zero,zero_sub,neg_neg] at z
    exact z.cast (by omega)
  have ga : Part (adj (adj W u) t) (k-1) a := by
    by_cases hk : 1 ≤ k
    · obtain ⟨nt,hT⟩ := ht hk
      exact hT _ ha' (gone_adj nt (gone_adj nu z.gone))
    · rw [ha'.neg_degree (by omega)]; exact .zero
  obtain ⟨b,hb,h⟩ := ga.split
  obtain ⟨c,hc,h'⟩ := h.split
  have p' : Part W (k+1) ((r - c * L t^2) * L u) := by
    have e := (h'.mul (hsq t)).cast (show k-1+2=k+1 by omega)
    convert p.add e using 1
    dsimp [t,r]
    linear_combination b * cube (erase x v)
  have hct := (hc.mul (hsq t)).cast (show k-1-1+2=k by omega)
  obtain ⟨d,hd,pd⟩ := ih _ (hr.sub hct) p'
  refine ⟨d,hd,?_⟩
  have h1 : Part (adj W v) k (f - r) := by
    rw [show f-r = _ from rem_eq hf hx]
    exact .term (components x hf).2.1 adj_mem
  have h2 : Part (adj W v) k (c * L t^2) := by
    rw [square_lift hx,← mul_assoc]
    exact .term ((hc.mul ((hl _).sub (.var _))).cast (by omega)) adj_mem
  convert (h1.add h2).add (pd.mono left_le) using 1
  dsimp [t,r]; ring

/-- For the second power, first cancel the projected pivot square, then
use first-power cancellation in the projected space. -/
theorem second_step (hw : ∀ w ∈ W, w x = 0) (hx : v x = 1) (hu : u x = 0)
    (nt : erase x v ∉ W)
    (ht : Top (adj W (erase x v)) (k+1)) (h1 : First (adj W (erase x v)) u k)
    (ih : Second W u k) : Second (adj W v) u k := by
  intro f hf hp
  let t := erase x v
  let r := remX x v f
  have hr := rem_deg hf x v
  obtain ⟨a,ha,p⟩ := rem_part hw hx hp
  rw [rem_mul x v (hsq u) (by rw [sq,D_mul,off hu]; ring)] at p
  have ha' := ha.cast (show k+2-2=k by omega)
  have z : Part W (k+3) (a * L u * L t^2) := by
    have z := (p.mul (hl u)).neg
    rw [sub_mul,mul_assoc,← pow_succ,cube,mul_zero,zero_sub,neg_neg,mul_right_comm] at z
    exact z.cast (by omega)
  have ga : Gone (adj W t) (a * L u) := gone_adj nt z.gone
  obtain ⟨b,hb,h⟩ := h1 _ ha' (ht _ (ha'.mul (hl u)) ga)
  obtain ⟨c,hc,h'⟩ := h.split
  have p' : Part W (k+2) ((r - b * L t^2) * L u^2) := by
    convert p.add (h'.mul (hsq t)) using 1
    dsimp [t,r]
    linear_combination c * cube (erase x v)
  have hbt := (hb.mul (hsq t)).cast (show k-2+2=k by omega)
  obtain ⟨d,hd,pd⟩ := ih _ (hr.sub hbt) p'
  refine ⟨d,hd,?_⟩
  have h'1 : Part (adj W v) k (f - r) := by
    rw [show f-r = _ from rem_eq hf hx]
    exact .term (components x hf).2.1 adj_mem
  have h'2 : Part (adj W v) k (b * L t^2) := by
    rw [square_lift hx,← mul_assoc]
    exact .term ((hb.mul ((hl _).sub (.var _))).cast (by omega)) adj_mem
  convert (h'1.add h'2).add (pd.mono left_le) using 1
  dsimp [t,r]; ring

omit [Fintype I] [CharP K 3] in
theorem swap_adj : adj (adj W u) v = adj (adj W v) u := sup_right_comm _ _ _

omit [Fintype I] [CharP K 3] in
theorem smaller (hw : ∀ w ∈ W, w x = 0) (hu : u x = 0) :
    ∀ w ∈ adj W u, w x = 0 := by
  intro z hz
  obtain ⟨w,h,c,rfl⟩ := peel hz
  simp [hw w h,hu]

omit [CharP K 3] in
theorem middle (hv : v ∉ W) (hu : u ∉ adj W v) :
    v ∉ adj W u := by
  have hn : u ∉ W := fun e => hu (left_le e)
  intro h
  have le : adj (adj W v) u ≤ adj W u := adj_le (adj_le left_le h) adj_mem
  have h' := Submodule.finrank_mono le
  rw [rank_adj hu,rank_adj hv,rank_adj hn] at h'
  omega

def Stage (I K : Type) [Fintype I] [Field K] (n : ℕ) (k : ℤ) : Prop :=
  (∀ W : Submodule K (I → K), finrank K W = n → ∀ u, u ∉ W →
    Cover (adj W u) (2*k+1) → First W u k) ∧
  (∀ W : Submodule K (I → K), finrank K W = n → ∀ u, u ∉ W →
    Cover (adj W u) (2*k+2) → Cover W (2*k+5) → Second W u k) ∧
  ∀ U : Submodule K (I → K), finrank K U = n+1 → Cover U (2*k+2) → Top U k

def Lower (I K : Type) [Fintype I] [Field K] (n : ℕ) : Prop :=
  ∀ m < n, ∀ l : ℤ, 0 ≤ l → Stage I K m l

omit [CharP K 3] in
theorem lower_top (low : Lower I K n) (hr : finrank K U ≤ n)
    (hk : 0 ≤ k) (h : Cover U (2*k+2)) : Top U k := by
  by_cases hu : U = ⊥
  · subst U
    intro f _ h
    have e : f = 0 := by simpa [Gone,Kill] using h
    rw [e]; exact .zero
  obtain ⟨_,V,u,_,_,nu,rfl⟩ := choose_coord hu
  rw [rank_adj nu] at hr
  exact (low _ (by omega : finrank K V < n) k hk).2.2 _ (rank_adj nu) h

theorem build_first (low : Lower I K n) (hk : 0 ≤ k)
    (prev : 1 ≤ k → Stage I K n (k-1)) (hr : finrank K W = n)
    (hu : u ∉ W) (h : Cover (adj W u) (2*k+1)) : First W u k := by
  have past {V : Submodule K (I → K)} {z : I → K} {x : I} (r : finrank K V = n)
      (hx : z x = 1) (hw : ∀ w ∈ V, w x = 0) (c : Cover (adj V z) (2*k+1))
      (hk' : 1 ≤ k) : erase x z ∉ V ∧ Top (adj V (erase x z)) (k-1) := by
    have a := erase_out hw hx c (by omega)
    have b := (proj_cover c x).sub (erase_adj hw z)
    rw [show 2*k+1-1=2*(k-1)+2 by omega] at b
    exact ⟨a,(prev hk').2.2 _ (by rw [rank_adj a,r]) b⟩
  by_cases hz : W = ⊥
  · subst W
    obtain ⟨x,c,hx,he⟩ := norm_row hu
    apply First.scale (c := c)
    apply first_base hx
    intro e
    rw [← he] at h
    exact (past hr hx (by simp) h e).symm
  obtain ⟨x,V,v,hw,hx,nv,rfl⟩ := choose_coord hz
  let z := u - u x • v
  have ez : z x = 0 := by simp [z,hx]
  have nz : z ∉ adj V v := by
    intro e
    exact hu (by simpa [z] using (adj V v).add_mem e ((adj V v).smul_mem (u x) adj_mem))
  have nz' : z ∉ V := fun e => nz (left_le e)
  have cz : Cover (adj (adj V v) z) (2*k+1) := by
    unfold z; rw [shift_in (adj_mem : v ∈ adj V v)]; exact h
  have r := rank_adj nv
  apply first_shift (adj_mem : v ∈ adj V v) (u x)
  apply first_step hw hx ez nz'
  · rw [swap_adj] at cz
    exact past (by rw [rank_adj nz']; omega) hx (smaller hw ez) cz
  · exact (low _ (by omega : finrank K V < n) k hk).1 _ rfl z nz'
      (cz.sub (adj_le (left_le.trans left_le) adj_mem))

theorem build_second (low : Lower I K n) (hk : 0 ≤ k)
    (one : ∀ W : Submodule K (I → K), finrank K W = n → ∀ u, u ∉ W →
      Cover (adj W u) (2*k+1) → First W u k)
    (hr : finrank K W = n) (hu : u ∉ W) (h : Cover (adj W u) (2*k+2))
    (hW : Cover W (2*k+5)) : Second W u k := by
  by_cases hz : W = ⊥
  · subst W
    obtain ⟨x,c,hx,he⟩ := norm_row hu
    rw [← he] at h
    have hw : ∀ w ∈ (⊥ : Submodule K (I → K)), w x = 0 := by simp
    apply Second.scale (c := c)
    apply second_base hx
    apply one _ hr _ (erase_out hw hx h (by omega))
    rw [show 2*k+1=2*k+2-1 by omega]
    exact (proj_cover h x).sub (erase_adj hw _)
  obtain ⟨x,V,v,hw,hx,nv,rfl⟩ := choose_coord hz
  let z := u - u x • v
  have ez : z x = 0 := by simp [z,hx]
  have nz : z ∉ adj V v := by
    intro e
    exact hu (by simpa [z] using (adj V v).add_mem e ((adj V v).smul_mem (u x) adj_mem))
  have nz' : z ∉ V := fun e => nz (left_le e)
  have cz : Cover (adj (adj V v) z) (2*k+2) := by
    unfold z; rw [shift_in (adj_mem : v ∈ adj V v)]; exact h
  have r := rank_adj nv
  have nt := erase_out hw hx hW (by omega)
  have rt : finrank K (adj V (erase x v)) = n := by rw [rank_adj nt]; omega
  apply second_shift (adj_mem : v ∈ adj V v) (u x)
  apply second_step hw hx ez nt
  · apply lower_top low rt.le (by omega)
    rw [show 2*(k+1)+2=2*k+5-1 by omega]
    exact (proj_cover hW x).sub (erase_adj hw _)
  · rw [swap_adj] at cz
    apply one _ rt _ (middle nz' (erase_out (smaller hw ez) hx cz (by omega)))
    rw [swap_adj,show 2*k+1=2*k+2-1 by omega]
    exact (proj_cover cz x).sub (erase_adj (smaller hw ez) _)
  · exact (low _ (by omega : finrank K V < n) k hk).2.1 _ rfl z nz'
      (cz.sub (adj_le (left_le.trans left_le) adj_mem)) (hW.sub left_le)

variable [Infinite K]

/-- Induct first on dimension and then on degree. Moving to a generic
hyperplane pays for the two extra degrees needed in the smaller dimension. -/
theorem stage_all (n : ℕ) : ∀ k : ℤ, 0 ≤ k → Stage I K n k := by
  induction n using Nat.strong_induction_on with
  | h n low =>
    intro k hk
    obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le hk
    induction d using Nat.strong_induction_on with
    | h d ih =>
      have prev (h : 1 ≤ (d : ℤ)) : Stage I K n ((d : ℤ)-1) := by
        rw [show (d : ℤ)-1 = ((d-1 : ℕ) : ℤ) by omega]
        exact ih (d-1) (by omega) (by omega)
      have a := fun W r u hu hc => build_first (I := I) (K := K) low hk prev
        (W := W) r (u := u) hu hc
      have b := fun W r u hu hc hm => build_second (I := I) (K := K) low hk a
        (W := W) r (u := u) hu hc hm
      refine ⟨a,b,?_⟩
      intro U r hU
      have ne : U ≠ ⊥ := by intro e; subst U; simp at r
      obtain ⟨W,u,hu,rfl,hW⟩ := generic hU ne
      rw [rank_adj hu] at r
      have rw' : finrank K W = n := Nat.succ.inj r
      have t := lower_top (U := W) (k := (d : ℤ)+2) low rw'.le (by omega)
        (by rw [show 2*((d : ℤ)+2)+2=2*d+2+4 by omega]; exact hW)
      have hW' : Cover W (2*(d : ℤ)+5) := by
        intro V hv nv S hs
        have := hW V hv nv S hs
        omega
      intro f hf hg
      obtain ⟨z,hz,he⟩ := b W rw' u hu hU hW' f hf
        (t _ (hf.mul (hsq u)) (Gone.down hu hg))
      exact (he.mono left_le).diff (.term hz adj_mem)

theorem top_all (h : Cover U 2) : Top U 0 := by
  exact lower_top (n := finrank K U) (fun i _ => stage_all i) le_rfl le_rfl (by simpa)

/-! ## The rows of four bases -/

section
omit [Infinite K] [CharP K 3]

abbrev F := ZMod 3
abbrev Idx (n : ℕ) := Fin 4 × Fin n
abbrev Bases (n : ℕ) := Fin 4 → Basis (Fin n) F (Fin n → F)

variable (ι : F →+* K) (b : Bases n)

def row (i : Fin n) (p : Idx n) : K := ι (b p.1 p.2 i)

def readRow (s : Fin 4) (i : Fin n) : (Idx n → K) →ₗ[K] K where
  toFun z := ∑ j, ι (((b s).repr (Pi.single i 1)) j) * z (s,j)
  map_add' z y := by simp [mul_add,sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun j _ => by ring

theorem decode (s : Fin 4) (i j : Fin n) :
    readRow ι b s i (row ι b j) = if j = i then 1 else 0 := by
  have e := congrArg (fun z : Fin n → F => ι (z j)) ((b s).sum_repr (Pi.single i 1))
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul] at e
  simpa [readRow,row,Pi.single_apply,apply_ite ι] using e

def rows (s : Finset (Fin n)) : Submodule K (Idx n → K) :=
  Submodule.span K (row ι b '' (s : Set (Fin n)))

theorem new_row {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    row ι b i ∉ rows ι b s := by
  have h : rows ι b s ≤ LinearMap.ker (readRow ι b 0 i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have ne : j ≠ i := by rintro rfl; exact hi hj
    rw [SetLike.mem_coe,LinearMap.mem_ker,decode,if_neg ne]
  intro hi'
  simpa [decode] using LinearMap.mem_ker.mp (h hi')

theorem block_zero {z : Idx n → K} (hz : z ∈ rows ι b univ) (s : Fin 4)
    (e : ∀ j, z (s,j) = 0) : z = 0 := by
  have hd (p : Idx n) : (∑ i, readRow ι b s i z * row ι b i p) = z p := by
    clear e
    unfold rows at hz
    induction hz using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j,_,rfl⟩ := ha
      simp [decode,ite_mul]
    | zero => simp
    | add a b _ _ ha hb => simp [add_mul,sum_add_distrib,ha,hb]
    | smul c a _ ha =>
      simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,ha]
  ext p
  rw [← hd p]
  simp [readRow,e]

theorem four_cover : Cover (rows ι b univ) 2 := by
  intro V hv _ S hs
  let T (s : Fin 4) := univ.filter fun j : Fin n => (s,j) ∈ S
  have bound (s : Fin 4) : finrank K V ≤ (T s).card := by
    let restrict : V →ₗ[K] (↥(T s) → K) :=
      { toFun := fun z j => z.val (s,j.val)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h : Function.Injective restrict := by
      apply (injective_iff_map_eq_zero _).mpr
      intro z he
      apply Subtype.ext
      apply block_zero ι b (hv z.property) s
      intro j
      by_cases a : (s,j) ∈ S
      · exact congrFun he ⟨j,mem_filter.mpr ⟨mem_univ _,a⟩⟩
      · exact hs _ z.property _ a
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective h
  have he : ∑ s, (T s).card = S.card := by
    simp only [T,card_filter]
    rw [← Fintype.sum_prod_type (f := fun p : Idx n => if p ∈ S then (1 : ℕ) else 0)]
    simp
  have hb := sum_le_sum (s := univ) (fun s _ => bound s)
  rw [he,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hb
  omega

end

omit [Infinite K] in
theorem rows_gone (ι : F →+* K) (b : Bases n) (s : Finset (Fin n)) (a : R (Idx n) K)
    (h : a * ∏ i ∈ s, L (row ι b i)^2 = 0) : Gone (rows ι b s) a := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    simp at h
    rw [h]; exact Kill.zero
  | @insert i s e ih =>
    have hr : rows ι b (insert i s) = adj (rows ι b s) (row ι b i) := by
      rw [rows,coe_insert,Set.image_insert_eq,Submodule.span_insert, sup_comm]
      rfl
    rw [hr]
    apply gone_adj (new_row ι b e)
    apply ih
    rwa [prod_insert e,← mul_assoc] at h

/-! ## Passage from the square-zero algebra to the Boolean cube -/

open MvPolynomial

section
omit [Infinite K] [CharP K 3]

omit [Fintype I] in
theorem unit_ne : (1 : R I K) ≠ 0 := by
  have he : squares I K ≤ RingHom.ker (MvPolynomial.eval (0 : I → K)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp
  intro e
  have hh : (1 : MvPolynomial I K) ∈ squares I K :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_one]; exact e)
  simpa using RingHom.mem_ker.mp (he hh)

/-- A nonzero class has at least one squarefree term. -/
theorem squarefree_term (p : MvPolynomial I K) (hp : red p ≠ 0) :
    ∃ t ∈ p.support, ∀ i, t i < 2 := by
  by_contra! h
  apply hp
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro t ht
  obtain ⟨i,hi⟩ := h t ht
  have dv : (MvPolynomial.X i : MvPolynomial I K)^2 ∣ monomial t (coeff t p) := by
    rw [X_pow_eq_monomial,monomial_dvd_monomial]
    refine ⟨Or.inr ?_,one_dvd _⟩
    exact Finsupp.single_le_iff.mpr hi
  obtain ⟨q,hq⟩ := dv
  rw [hq,map_mul,map_pow,show red (MvPolynomial.X i : MvPolynomial I K) = X i from rfl,
    xx,zero_mul]

def form (u : I → K) : MvPolynomial I K :=
  ∑ i, C (u i) * MvPolynomial.X i

theorem form_red (u : I → K) : red (form u) = L u := by
  have h (i : I) : C (u i) * MvPolynomial.X i = u i • (MvPolynomial.X i : MvPolynomial I K) :=
    (Algebra.smul_def (u i) (MvPolynomial.X i : MvPolynomial I K)).symm
  simp only [form,h,map_sum,map_smul,line,X]

theorem form_hom (u : I → K) : (form u).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X K i).C_mul _

variable {J : Type} (u : J → I → K) (a : J → K)

def test (j : J) := (form (u j) - C (a j))^2 - 1

theorem test_deg (j : J) : (test u a j).totalDegree ≤ 2 := by
  unfold test
  apply le_trans (totalDegree_sub _ _)
  apply max_le _ (by simp)
  apply le_trans (totalDegree_pow _ _)
  have h := (totalDegree_sub_C_le (form (u j)) (a j)).trans (form_hom _).totalDegree_le
  omega

theorem test_err (j : J) : (test u a j - form (u j)^2).totalDegree ≤ 1 := by
  rw [show test u a j - form (u j)^2 =
    C (-(a j+a j)) * form (u j) + C (a j ^ 2 - 1) by
      simp only [test,map_neg,map_add,map_sub,map_pow,map_one]; ring]
  apply le_trans (totalDegree_add _ _)
  exact max_le ((form_hom _).C_mul _).totalDegree_le (by rw [totalDegree_C]; exact Nat.zero_le _)

def orig (s : Finset J) := ∏ j ∈ s, form (u j)^2
def shifted (s : Finset J) := ∏ j ∈ s, test u a j

theorem orig_hom (s : Finset J) : (orig u s).IsHomogeneous (2*s.card) := by
  simpa [orig,mul_comm] using IsHomogeneous.prod s (fun j => form (u j)^2)
    (fun _ => 2) (fun j _ => (form_hom _).pow 2)

/-- Translating and subtracting constants only changes terms below the top degree. -/
theorem shifted_err (s : Finset J) :
    shifted u a s = orig u s ∨ (shifted u a s - orig u s).totalDegree < 2*s.card := by
  induction s using Finset.induction_on with
  | empty => left; simp [shifted,orig]
  | @insert j s hj ih =>
    right
    rw [show shifted u a (insert j s) = test u a j * shifted u a s from prod_insert hj,
      show orig u (insert j s) = form (u j)^2 * orig u s from prod_insert hj,card_insert_of_notMem hj]
    have h : ((test u a j - form (u j)^2) * orig u s).totalDegree < 2*(s.card+1) := by
      apply lt_of_le_of_lt (totalDegree_mul _ _)
      have := test_err u a j
      have := (orig_hom u s).totalDegree_le
      omega
    rcases ih with ih | ih
    · rw [ih,← sub_mul]; exact h
    · rw [show test u a j * shifted u a s - form (u j)^2 * orig u s =
        test u a j * (shifted u a s - orig u s) +
          (test u a j - form (u j)^2) * orig u s by ring]
      apply lt_of_le_of_lt (totalDegree_add _ _)
      refine max_lt ?_ h
      apply lt_of_le_of_lt (totalDegree_mul _ _)
      have := test_deg u a j
      omega

theorem boolean_point (s : Finset J) (h : red (orig u s) ≠ 0) :
    ∃ z : I → K, (∀ i, z i = 0 ∨ z i = 1) ∧
      ∀ j ∈ s, ((MvPolynomial.eval z) (form (u j)) - a j)^2 ≠ 1 := by
  obtain ⟨t,ht,ht2⟩ := squarefree_term _ h
  have hn := MvPolynomial.mem_support_iff.mp ht
  have he : t.degree = 2*s.card := by
    exact of_not_not fun e => hn ((orig_hom u s).coeff_eq_zero e)
  have hd := (orig_hom u s).totalDegree (fun e => hn (by rw [e,coeff_zero]))
  have hc : coeff t (shifted u a s) ≠ 0 ∧ (shifted u a s).totalDegree = t.degree := by
    rcases shifted_err u a s with h' | h'
    · rw [h',he]; exact ⟨hn,hd⟩
    have eq := coeff_eq_zero_of_totalDegree_lt (f := shifted u a s - orig u s) (d := t)
      (by rw [← (orig_hom u s).degree_eq_sum_deg_support ht]; exact h')
    rw [coeff_sub,sub_eq_zero] at eq
    refine ⟨by rwa [eq],?_⟩
    have e := totalDegree_add_eq_right_of_totalDegree_lt (h'.trans_eq hd.symm)
    rwa [sub_add_cancel,hd,← he] at e
  obtain ⟨z,hz,hz'⟩ := combinatorial_nullstellensatz_exists_eval_nonzero _ _ hc.1 hc.2
    (fun _ => {0,1}) (fun i => by simpa using ht2 i)
  refine ⟨z,by simpa using hz,?_⟩
  intro j hj hj'
  apply hz'
  rw [shifted,map_prod]
  apply Finset.prod_eq_zero hj
  simp [test,hj']
end

theorem nonvanishing (ι : F →+* K) (b : Bases n) :
    red (orig (row ι b) univ) ≠ 0 := by
  intro h
  have h' : Gone (rows ι b univ) 1 := by
    apply rows_gone
    simpa only [orig,map_prod,map_pow,form_red,one_mul] using h
  exact unit_ne ((top_all (four_cover ι b) _ H.one h').low le_rfl)

omit [CharP K 3] [Infinite K] in
theorem eval_row (ι : F →+* K) (b : Bases n) (z : Idx n → K)
    (hz : ∀ i, z i = 0 ∨ z i = 1) (j : Fin n) :
    MvPolynomial.eval z (form (row ι b j)) =
      ι ((∑ p ∈ univ.filter (fun p => z p = 1), b p.1 p.2) j) := by
  simp only [form,row,map_sum,map_mul,eval_C,eval_X,Finset.sum_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rcases hz p with h | h <;> simp [h]

theorem represent (ι : F →+* K) (b : Bases n) (v : Fin n → F) :
    ∃ S : Finset (Idx n), ∑ p ∈ S, b p.1 p.2 = v := by
  obtain ⟨z,hz,h⟩ := boolean_point (row ι b) (fun i => ι (v i)) univ (nonvanishing ι b)
  refine ⟨univ.filter (fun p => z p = 1),?_⟩
  ext i
  by_contra hn
  apply h i (mem_univ i)
  rw [eval_row ι b z hz,← map_sub,← map_pow]
  have sq_one : ∀ a : ZMod 3, a ≠ 0 → a^2 = 1 := by decide
  rw [sq_one _ (sub_ne_zero.mpr hn),map_one]

end FourBases
end

theorem OMA.solution : OMA.R_opg_the_additive_basis_conjecture_R2.H1 := by
  refine ⟨4,?_⟩
  intro n _ b v
  exact FourBases.represent (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) b v
