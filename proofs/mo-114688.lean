import OMAStatements.S_mo_114688

namespace OMA.S_mo_114688

universe u


noncomputable section

open Cardinal Filter Topology

abbrev K := ZMod 3
abbrev Vec (A : Type u) := A →₀ K

variable {A : Type u} [AddCommGroup A]

def shift (a : A) (v : Vec A) : Vec A :=
  Finsupp.domCongr (Equiv.addLeft a) v

@[simp] lemma shift_apply (a : A) (v : Vec A) (d : A) :
    shift a v d = v (-a + d) := by
  classical
  simp [shift]

@[simp] lemma shift_zero (a : A) : shift a 0 = 0 := by
  ext
  simp

@[simp] lemma zero_shift (v : Vec A) : shift 0 v = v := by
  ext
  simp

lemma shift_add (a : A) (v w : Vec A) :
    shift a (v + w) = shift a v + shift a w := by
  ext
  simp

lemma shift_shift (a b : A) (v : Vec A) :
    shift a (shift b v) = shift (a + b) v := by
  ext
  simp [add_assoc]

structure Form (A : Type u) [AddCommGroup A] where
  b : Vec A →+ Vec A →+ K
  alt : ∀ v, b v v = 0
  inv : ∀ a v w, b (shift a v) (shift a w) = b v w

variable (F : Form A)

lemma Form.skew (v w : Vec A) : F.b v w + F.b w v = 0 := by
  rw [add_comm]
  simpa [map_add, F.alt] using F.alt (v + w)

structure Elt {A : Type u} [AddCommGroup A] (F : Form A) where
  v : Vec A
  z : K
  a : A

namespace Elt

variable {F}
lemma ext {x y : Elt F} (hv : x.v = y.v) (hz : x.z = y.z) (ha : x.a = y.a) :
    x = y := by
  cases x
  cases y
  congr

instance : Mul (Elt F) :=
  ⟨fun x y => ⟨x.v + shift x.a y.v, x.z + y.z + F.b x.v (shift x.a y.v), x.a + y.a⟩⟩

instance : One (Elt F) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (Elt F) := ⟨fun x => ⟨-shift (-x.a) x.v, -x.z, -x.a⟩⟩

@[simp] lemma mul_v (x y : Elt F) : (x * y).v = x.v + shift x.a y.v := rfl
@[simp] lemma mul_z (x y : Elt F) :
    (x * y).z = x.z + y.z + F.b x.v (shift x.a y.v) := rfl
@[simp] lemma mul_a (x y : Elt F) : (x * y).a = x.a + y.a := rfl
@[simp] lemma one_v : (1 : Elt F).v = 0 := rfl
@[simp] lemma one_z : (1 : Elt F).z = 0 := rfl
@[simp] lemma one_a : (1 : Elt F).a = 0 := rfl
@[simp] lemma inv_v (x : Elt F) : x⁻¹.v = -shift (-x.a) x.v := rfl
@[simp] lemma inv_z (x : Elt F) : x⁻¹.z = -x.z := rfl
@[simp] lemma inv_a (x : Elt F) : x⁻¹.a = -x.a := rfl

instance : Group (Elt F) where
  one_mul x := by apply ext <;> simp
  mul_one x := by apply ext <;> simp
  inv_mul_cancel x := by apply ext <;> simp [F.alt]
  mul_assoc x y z := by
    apply ext
    · simp [shift_add, shift_shift, add_assoc]
    · simp only [mul_z, mul_a, mul_v, shift_add, map_add, AddMonoidHom.add_apply]
      rw [← shift_shift, F.inv]
      abel
    · simp [add_assoc]

variable (F)

def s (a : A) : Elt F := ⟨0, 0, a⟩
def center (z : K) : Elt F := ⟨0, z, 0⟩
def liftV (v : Vec A) : Elt F := ⟨v, 0, 0⟩

lemma s_inj : Function.Injective (s F) :=
  fun _ _ he => congrArg Elt.a he

instance [Infinite A] : Infinite (Elt F) := Infinite.of_injective _ (s_inj F)


end Elt

section Averages

def UnitRange {X : Type u} (f : X → ℝ) : Prop := ∀ x, f x ∈ Set.Icc 0 1

structure Avg (X : Type u) where
  ev : (X → ℝ) → ℝ
  bounds : ∀ f, UnitRange f → ev f ∈ Set.Icc 0 1
  mass : ev (fun _ => 1) = 1
  add : ∀ f g, UnitRange f → UnitRange g → UnitRange (f + g) →
    ev (f + g) = ev f + ev g

variable {X : Type u}

def Avg.point (x : X) : Avg X :=
  ⟨fun f => f x, fun _ hf => hf x, rfl, fun _ _ _ _ _ => rfl⟩

universe v

def Avg.bind {Y : Type v} (M : Avg X) (N : X → Avg Y) : Avg Y where
  ev f := M.ev fun x => (N x).ev f
  bounds f hf := M.bounds _ fun x => (N x).bounds _ hf
  mass := by simp [Avg.mass]
  add f g hf hg hfg := by
    have e : (fun x => (N x).ev (f + g)) =
        (fun x => (N x).ev f) + (fun x => (N x).ev g) :=
      funext fun x => (N x).add f g hf hg hfg
    rw [e, M.add]
    · exact fun x => (N x).bounds f hf
    · exact fun x => (N x).bounds g hg
    · rw [← e]
      exact fun x => (N x).bounds _ hfg

def Avg.ofSet (s : Finset X) (hs : s.Nonempty) : Avg X where
  ev f := (∑ x ∈ s, f x) / s.card
  bounds f hf := by
    have hc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hf i).1) hc.le, ?_⟩
    rw [div_le_iff₀ hc, one_mul]
    simpa using (Finset.sum_le_sum (s := s) fun i _ => (hf i).2)
  mass := by
    have hc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
    simpa using div_self hc.ne'
  add f g _ _ _ := by simp [Finset.sum_add_distrib, add_div]

lemma Avg.limit {ι : Type u} (U : Ultrafilter ι) (M : ι → Avg X) :
    ∃ L : Avg X, ∀ f, UnitRange f →
      Tendsto (fun i => (M i).ev f) U (𝓝 (L.ev f)) := by
  classical
  have aux : ∀ f, UnitRange f → ∃ y ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun i => (M i).ev f) U (𝓝 y) := by
    intro f hf
    let g := fun i => (M i).ev f
    have h : (Ultrafilter.map g U : Filter ℝ) ≤ 𝓟 (Set.Icc 0 1) := by
      rw [Ultrafilter.coe_map, le_principal_iff]
      change ∀ᶠ i in (U : Filter ι), g i ∈ Set.Icc 0 1
      exact Eventually.of_forall fun i => (M i).bounds f hf
    obtain ⟨y, hy, ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
    rw [Ultrafilter.coe_map] at ht
    exact ⟨y, hy, ht⟩
  let e := fun f => if h : UnitRange f then (aux f h).choose else 0
  have hev : ∀ f, UnitRange f → e f ∈ Set.Icc 0 1 ∧
      Tendsto (fun i => (M i).ev f) U (𝓝 (e f)) := by
    intro f hf
    simpa only [e, dif_pos hf] using (aux f hf).choose_spec
  refine ⟨⟨e, fun f hf => (hev f hf).1, ?_, ?_⟩, fun f hf => (hev f hf).2⟩
  · have h := (hev (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)).2
    simp only [Avg.mass] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · intro f g hf hg hfg
    have h := (hev (f + g) hfg).2
    simp only [Avg.add _ f g hf hg hfg] at h
    exact tendsto_nhds_unique h ((hev f hf).2.add (hev g hg).2)

def translated (a : A) (f : A → ℝ) : A → ℝ := fun x => f (a + x)

lemma tr_unit (a : A) {f : A → ℝ} (hf : UnitRange f) :
    UnitRange (translated a f) := fun _ => hf _

def Good (n : ℕ) (M : Avg A) (a : A) : Prop :=
  ∀ f, UnitRange f → |M.ev (translated a f) - M.ev f| ≤ 1 / (↑n + 1 : ℝ)

def smooth (n : ℕ) (M : Avg A) (a : A) : Avg A :=
  (Avg.ofSet (Finset.range (n+1)) ⟨0, Finset.mem_range.mpr (by omega)⟩).bind
    (fun i => M.bind (fun x => Avg.point (i • a + x)))

lemma smooth_ev (n : ℕ) (M : Avg A) (a : A) (f : A → ℝ) :
    (smooth n M a).ev f =
    (∑ i ∈ Finset.range (n+1), M.ev (translated (i • a) f)) / (↑n + 1) := by
  simp [smooth, Avg.ofSet, Avg.bind, Avg.point]
  rfl

lemma good_self (n : ℕ) (M : Avg A) (a : A) : Good n (smooth n M a) a := by
  intro f hf
  let w := fun i : ℕ => M.ev (translated (i • a) f)
  have eq : ∀ i : ℕ, translated (i • a) (translated a f) =
      translated ((i+1) • a) f := by
    intro i
    funext x
    simp [translated, succ_nsmul, add_comm, add_left_comm]
  rw [smooth_ev, smooth_ev, ← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [eq]
  change |(∑ i ∈ Finset.range (n+1), (w (i+1) - w i)) / _| ≤ _
  rw [Finset.sum_range_sub, abs_div, abs_of_pos (by positivity : (0:ℝ) < ↑n+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hw (i) : 0 ≤ w i ∧ w i ≤ 1 := M.bounds _ (tr_unit _ hf)
  have h0 := hw 0
  have hn := hw (n+1)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma good_preserved (n : ℕ) (M : Avg A) (a b : A) (h : Good n M b) :
    Good n (smooth n M a) b := by
  intro f hf
  rw [smooth_ev, smooth_ev, ← sub_div, ← Finset.sum_sub_distrib,
    abs_div, abs_of_pos (by positivity : (0:ℝ) < ↑n+1)]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ↑n+1)).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (n+1), (1 : ℝ) / (↑n+1) := by
      apply Finset.sum_le_sum
      intro i _
      have eq : translated (i • a) (translated b f) =
          translated b (translated (i • a) f) := by
        funext x
        simp [translated, add_left_comm]
      rw [eq]
      exact h _ (tr_unit _ hf)
    _ = _ := by simp [mul_comm]

lemma finite_good (n : ℕ) (s : Finset A) : ∃ M : Avg A, ∀ a ∈ s, Good n M a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Avg.point 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨smooth n M a, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact good_self _ _ _
    · exact good_preserved _ _ _ _ (hM _ h)


lemma abelian_avg (A : Type u) [AddCommGroup A] :
    ∃ M : Avg A, ∀ a f, UnitRange f → M.ev (translated a f) = M.ev f := by
  classical
  choose M hM using fun i : Finset A × ℕ => finite_good i.2 i.1
  let U : Ultrafilter (Finset A × ℕ) := Ultrafilter.of atTop
  have hu : (U : Filter (Finset A × ℕ)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨L, hL⟩ := Avg.limit U M
  refine ⟨L, ?_⟩
  intro a f hf
  have ht := ((hL _ (tr_unit a hf)).sub (hL _ hf)).abs
  have hsnd : Tendsto (fun i : Finset A × ℕ => i.2) U atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [(eventually_ge_atTop ((∅ : Finset A), n)).filter_mono hu] with i hi
    exact hi.2
  have ht' : Tendsto (fun i : Finset A × ℕ => (1:ℝ) / (↑i.2 + 1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hsnd
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_tendsto_of_tendsto ht ht'
  filter_upwards [(eventually_ge_atTop (({a} : Finset A), 0)).filter_mono hu] with i hi
  exact hM i a (hi.1 (Finset.mem_singleton_self a)) f hf

end Averages

namespace Elt

variable {F}

def box (D : Finset A) : Set (Elt F) :=
  {x | x.a = 0 ∧ x.v.support ⊆ D}

lemma box_finite (D : Finset A) : (box (F := F) D).Finite := by
  classical
  let t : box (F := F) D → (D → K) × K := fun x => (fun i => x.val.v i, x.val.z)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective t
  intro x y h
  apply Subtype.ext
  apply ext
  · ext d
    by_cases hd : d ∈ D
    · exact congrFun (congrArg Prod.fst h) ⟨d, hd⟩
    · have hx : d ∉ x.val.v.support := fun hh => hd (x.property.2 hh)
      have hy : d ∉ y.val.v.support := fun hh => hd (y.property.2 hh)
      rw [Finsupp.notMem_support_iff] at hx hy
      exact hx.trans hy.symm
  · exact congrArg Prod.snd h
  · exact x.property.1.trans y.property.1.symm

lemma box_mul {D : Finset A} {x y : Elt F} (hx : x ∈ box D) (hy : y ∈ box D) :
    x * y ∈ box D := by
  classical
  refine ⟨by simp [hx.1, hy.1], ?_⟩
  simp only [mul_v, hx.1, zero_shift]
  exact Finsupp.support_add.trans (Finset.union_subset hx.2 hy.2)

def kernelBox (D : Finset A) : Subgroup (Elt F) where
  carrier := box D
  one_mem' := ⟨rfl, by simp⟩
  mul_mem' := box_mul
  inv_mem' := by
    intro x hx
    exact ⟨by simp [hx.1], by simpa [hx.1] using hx.2⟩

lemma local_finite (S : Finset (Elt F)) (hs : ∀ x ∈ S, x.a = 0) :
    ∃ H : Subgroup (Elt F), (H : Set (Elt F)).Finite ∧
      (∀ x ∈ H, x.a = 0) ∧ ∀ x ∈ S, x ∈ H := by
  classical
  let D := S.biUnion (fun x => x.v.support)
  exact ⟨kernelBox D, box_finite D, fun _ hx => hx.1,
    fun x hx => ⟨hs _ hx, fun _ hi => Finset.mem_biUnion.mpr ⟨x, hx, hi⟩⟩⟩

lemma kernel_avg (F : Form A) :
    ∃ L : Avg (Elt F), ∀ g : Elt F, g.a = 0 →
      ∀ f, UnitRange f → L.ev (fun x => f (g * x)) = L.ev f := by
  classical
  let T := fun D : Finset A => (box_finite (F := F) D).toFinset
  have mem (D : Finset A) (x : Elt F) : x ∈ T D ↔ x ∈ box D := Set.Finite.mem_toFinset _
  have hne (D) : (T D).Nonempty := ⟨1, (mem _ _).mpr ⟨rfl, by simp⟩⟩
  let U : Ultrafilter (Finset A) := Ultrafilter.of atTop
  have hu : (U : Filter (Finset A)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨L, hL⟩ := Avg.limit U (fun D => Avg.ofSet (T D) (hne D))
  refine ⟨L, ?_⟩
  intro g hg f hf
  apply tendsto_nhds_unique _ (hL f hf)
  apply (hL (fun x => f (g * x)) (fun _ => hf _)).congr'
  filter_upwards [(eventually_ge_atTop g.v.support).filter_mono hu] with D hD
  simp only [Avg.ofSet]
  congr 1
  apply Finset.sum_bij (fun x _ => g * x)
  · intro x hx
    exact (mem _ _).mpr (box_mul ⟨hg, hD⟩ ((mem _ _).mp hx))
  · exact fun _ _ _ _ h => mul_left_cancel h
  · intro y hy
    have hgi : g⁻¹ ∈ kernelBox (F := F) D :=
      (kernelBox D).inv_mem (show g ∈ kernelBox D from ⟨hg, hD⟩)
    exact ⟨g⁻¹ * y, (mem _ _).mpr (box_mul hgi ((mem _ _).mp hy)), by simp⟩
  · exact fun _ _ => rfl

lemma group_avg (F : Form A) :
    ∃ L : Avg (Elt F), ∀ g : Elt F, ∀ f, UnitRange f →
      L.ev (fun x => f (g * x)) = L.ev f := by
  obtain ⟨M, hM⟩ := abelian_avg A
  obtain ⟨N, hN⟩ := kernel_avg F
  refine ⟨M.bind (fun a => N.bind fun x => Avg.point (s F a * x)), ?_⟩
  intro g f hf
  let w := fun a => N.ev (fun x => f (s F a * x))
  have hw : UnitRange w := fun a => N.bounds _ (fun _ => hf _)
  change M.ev (fun a => N.ev (fun x => f (g * (s F a * x)))) = M.ev w
  rw [← hM g.a w hw]
  apply congrArg M.ev
  funext a
  let y := s F (g.a + a)
  let k := y⁻¹ * (g * s F a)
  have hk : k.a = 0 := by simp [k, y, s]
  change _ = N.ev (fun x => f (y * x))
  rw [← hN k hk (fun x => f (y * x)) (fun _ => hf _)]
  simp [k, mul_assoc]

lemma amenable (F : Form A) : Amenable (Elt F) := by
  classical
  obtain ⟨L, hL⟩ := group_avg F
  let χ := fun (S : Set (Elt F)) (x : Elt F) => if x ∈ S then (1:ℝ) else 0
  have hχ (S) : UnitRange (χ S) := by
    intro x
    simp only [χ]
    split <;> simp
  refine ⟨fun S => L.ev (χ S), fun S => (L.bounds _ (hχ S)).1, ?_, ?_, ?_⟩
  · simpa [χ] using L.mass
  · intro S T h
    have e : χ (S ∪ T) = χ S + χ T := by
      funext x
      by_cases hx : x ∈ S
      · have ht := Set.disjoint_left.mp h hx
        simp [χ, hx, ht]
      · simp [χ, hx]
    change L.ev (χ (S ∪ T)) = L.ev (χ S) + L.ev (χ T)
    rw [e]
    exact L.add _ _ (hχ _) (hχ _) (by rw [← e]; exact hχ _)
  · intro g S
    change L.ev (χ ((fun a => g * a) '' S)) = L.ev (χ S)
    rw [← hL g (χ ((fun a => g * a) '' S)) (hχ _)]
    apply congrArg L.ev
    funext x
    have he : g * x ∈ (fun a => g * a) '' S ↔ x ∈ S := by
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact (mul_left_cancel hyx : y = x) ▸ hy
      · exact fun hx => ⟨x, hx, rfl⟩
    simp only [χ, he]
end Elt

def PropertyP (F : Form A) (h : A) : Prop :=
  ∀ X : Set (Vec A), #A ≤ #X →
    ∃ v ∈ X, ∃ w ∈ X, F.b (shift h v) w ≠ 0

lemma escape (hA : ℵ₀ < #A) (X : Set (Vec A)) (hX : #X < #A) :
    ∃ a : A, ∀ v ∈ X, shift a v ∈ X → v = 0 := by
  classical
  let enc : ∀ v : X, ↥(v.val.support) ↪ ℕ :=
    fun v => (Fintype.equivFin _).toEmbedding.trans ⟨Fin.val, fun _ _ he => Fin.ext he⟩
  by_contra! hc
  choose v hv hw hn using hc
  have hs (a : A) : (v a).support.Nonempty := by
    exact Finset.nonempty_iff_ne_empty.mpr (by simpa using hn a)
  let d := fun a => (hs a).choose
  have hd (a : A) : d a ∈ (v a).support := (hs a).choose_spec
  have he (a : A) : a + d a ∈ (shift a (v a)).support := by
    simpa [Finsupp.mem_support_iff] using hd a
  let key := fun (x : X) (j : A) (hj : j ∈ x.val.support) => (x, enc x ⟨j, hj⟩)
  have recover (x y : X) (i j : A) (hi : i ∈ x.val.support) (hj : j ∈ y.val.support)
      (h : key x i hi = key y j hj) : i = j := by
    have heq : x = y := congrArg Prod.fst h
    subst y
    exact congrArg Subtype.val ((enc x).injective (congrArg Prod.snd h))
  let rep := fun a => (key ⟨v a, hv a⟩ (d a) (hd a),
    key ⟨shift a (v a), hw a⟩ (a + d a) (he a))
  have inj : Function.Injective rep := by
    intro a b hab
    have h₁ : d a = d b := recover _ _ _ _ _ _ (congrArg Prod.fst hab)
    have h₂ : a + d a = b + d b := recover _ _ _ _ _ _ (congrArg Prod.snd hab)
    exact add_right_cancel (h₁ ▸ h₂ : a + d b = b + d b)
  have hm := mk_le_of_injective inj
  let κ := max #X ℵ₀
  have hk : ℵ₀ ≤ κ := le_max_right _ _
  have hκ : #(X × ℕ) ≤ κ := by
    rw [mk_prod, mk_nat]
    simpa using (mul_le_mul' (le_max_left #X ℵ₀) hk).trans (Cardinal.mul_eq_self hk).le
  have hh : #((X × ℕ) × (X × ℕ)) ≤ κ := by
    rw [mk_prod]
    simpa using (mul_le_mul' hκ hκ).trans (Cardinal.mul_eq_self hk).le
  exact (max_lt hX hA).not_ge (hm.trans hh)

namespace Elt

variable {F}

lemma form_comm (x y : Elt F) (hx : x.a = 0) (hy : y.a = 0) (hc : x * y = y * x) :
    F.b x.v y.v = 0 := by
  have hz := congrArg Elt.z hc
  simp only [mul_z, hx, hy, zero_shift, add_comm y.z x.z] at hz
  have h : F.b x.v y.v = F.b y.v x.v := add_left_cancel hz
  have hh := F.skew x.v y.v
  rw [← h, ← two_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by decide)

lemma conj_v (g x : Elt F) (hx : x.a = 0) :
    (g * x * g⁻¹).v = shift g.a x.v := by
  simp [hx, show shift g.a (-shift (-g.a) g.v) = -g.v by ext; simp,
    add_comm, add_left_comm]

lemma conj_a (g x : Elt F) : (g * x * g⁻¹).a = x.a := by
  simp only [mul_a, inv_a]
  abel

variable [TopologicalSpace (Elt F)] [T2Space (Elt F)] [IsTopologicalGroup (Elt F)]

lemma center_gap (F : Form A) [TopologicalSpace (Elt F)] [T2Space (Elt F)] :
    ∀ᶠ x : Elt F in 𝓝 1, x.a = 0 → x.v = 0 → x = 1 := by
  let D := Set.range (center F) \ {1}
  have hD : D.Finite := (Set.finite_range (center F)).subset Set.sdiff_subset
  have h : Dᶜ ∈ 𝓝 (1 : Elt F) := hD.isClosed.isOpen_compl.mem_nhds (by simp [D])
  filter_upwards [h] with x hx
  intro ha hv
  by_contra hne
  exact hx ⟨⟨x.z, by apply ext <;> simp [center, hv, ha]⟩, hne⟩

lemma small_commute (F : Form A) [TopologicalSpace (Elt F)] [T2Space (Elt F)]
    [IsTopologicalGroup (Elt F)] :
    ∃ U ∈ 𝓝 (1 : Elt F), ∀ x ∈ U, ∀ y ∈ U,
      x.a = 0 → y.a = 0 → F.b x.v y.v = 0 := by
  let c := fun p : Elt F × Elt F => (p.1 * p.2) * (p.2 * p.1)⁻¹
  have ht : Tendsto c (𝓝 (1, 1)) (𝓝 1) := by
    have hc : Continuous c := by unfold c; fun_prop
    simpa [c] using hc.tendsto ((1 : Elt F), (1 : Elt F))
  have h := ht.eventually (center_gap F)
  rw [nhds_prod_eq] at h
  obtain ⟨U, hu, W, hw, hsub⟩ := Filter.mem_prod_iff.mp h
  refine ⟨U ∩ W, inter_mem hu hw, ?_⟩
  intro x hx y hy ha hb
  apply form_comm x y ha hb
  apply mul_inv_eq_one.mp
  have hcent : (c (x,y)).a = 0 → (c (x,y)).v = 0 → c (x,y) = 1 :=
    hsub (show (x,y) ∈ U ×ˢ W from ⟨hx.1, hy.2⟩)
  exact hcent (by simp [c, ha, hb]) (by simp [c, ha, hb]; abel)

lemma kernel_gap (hA : ℵ₀ < #A) {h : A} (hp : PropertyP F h) :
    ∀ᶠ x : Elt F in 𝓝 1, x.a = 0 → x = 1 := by
  obtain ⟨U, hu, hcomm⟩ := small_commute F
  let X := {v : Vec A | ∃ x : Elt F, x ∈ U ∧ s F h * x * (s F h)⁻¹ ∈ U ∧
    x.a = 0 ∧ x.v = v}
  have hsmall : #X < #A := by
    by_contra! hg
    obtain ⟨v, ⟨x, hx, htx, ha, rfl⟩, w, ⟨y, hy, hty, hb, rfl⟩, hn⟩ := hp X hg
    have he := hcomm _ htx _ hy (by rw [conj_a, ha]) hb
    rw [conj_v _ _ ha] at he
    exact hn he
  obtain ⟨a, ha⟩ := escape hA X hsmall
  have ht (g : Elt F) : Tendsto (fun x => g * x * g⁻¹) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun x => g * x * g⁻¹) := by fun_prop
    simpa using hc.tendsto 1
  have hX : ∀ᶠ x : Elt F in 𝓝 1, x.a = 0 → x.v ∈ X := by
    filter_upwards [hu, (ht (s F h)) hu] with x hx hx'
    exact fun he => ⟨x, hx, hx', he, rfl⟩
  filter_upwards [hX, (ht (s F a)).eventually hX, center_gap F] with x hx ht' hz
  intro he
  apply hz he
  apply ha _ (hx he)
  have htx := ht' (by rw [conj_a, he])
  rw [conj_v _ _ he] at htx
  exact htx

lemma comm_cont (b : Elt F) :
    Tendsto (fun x : Elt F => x * b * x⁻¹ * b⁻¹) (𝓝 1) (𝓝 1) := by
  have hc : Continuous (fun x : Elt F => x * b * x⁻¹ * b⁻¹) :=
    ((continuous_id.mul (continuous_const (y := b))).mul continuous_inv).mul continuous_const
  simpa using hc.tendsto 1

set_option maxHeartbeats 800000 in
lemma discrete (hA : ℵ₀ < #A) {h : A} (hp : PropertyP F h) :
    IsOpen ({1} : Set (Elt F)) := by
  classical
  let b := liftV F (Finsupp.single 0 1)
  have ht := comm_cont b
  have hgap := kernel_gap hA hp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain rfl : x = 1 := hx
  filter_upwards [hgap, ht.eventually hgap] with y hy hc
  have ha : (y * b * y⁻¹ * b⁻¹).a = 0 := by rw [mul_a, conj_a, inv_a, add_neg_cancel]
  have he : y * b * y⁻¹ = b := mul_inv_eq_one.mp (hc ha)
  have hf := congrArg Elt.v he
  rw [conj_v _ _ (by rfl)] at hf
  change y = 1
  apply hy
  by_contra hn
  have hv := DFunLike.congr_fun hf y.a
  simp [b, liftV, Finsupp.single_apply, hn, Ne.symm hn] at hv

end Elt

theorem disproof_of_form {h : A} (hA : ℵ₀ < #A) (hp : PropertyP F h) :
    ¬ (type_of% @OMA.S_mo_114688.main.{u}) := by
  haveI : Infinite A := Cardinal.infinite_iff.mpr hA.le
  intro H
  obtain ⟨t, ht, hg, hn⟩ := H (Elt F) inferInstance (Elt.amenable F)
  letI := t
  letI := ht
  letI := hg
  exact hn (Elt.discrete hA hp)

section Basis

def pairing (f : A → K) (v w : Vec A) : K :=
  v.sum (fun a x => w.sum (fun b y => x * y * f (a - b)))

lemma pairing_add_left (f : A → K) (v w z : Vec A) :
    pairing f (v + w) z = pairing f v z + pairing f w z := by
  classical
  unfold pairing
  apply Finsupp.sum_add_index'
  · intro a
    simp
  · intro a x y
    simp [Finsupp.sum, add_mul, Finset.sum_add_distrib]

lemma pairing_add_right (f : A → K) (v w z : Vec A) :
    pairing f v (w + z) = pairing f v w + pairing f v z := by
  classical
  unfold pairing
  have aux (a : A) (x : K) :
      (w + z).sum (fun b y => x * y * f (a - b)) =
      w.sum (fun b y => x * y * f (a - b)) + z.sum (fun b y => x * y * f (a - b)) := by
    apply Finsupp.sum_add_index'
    · intro b
      simp
    · intro b y t
      simp [mul_add, add_mul]
  simp_rw [aux]
  simp [Finsupp.sum, Finset.sum_add_distrib]

lemma pairing_neg (f : A → K) (hf : ∀ a, f (-a) = -f a) (v w : Vec A) :
    pairing f v w = -pairing f w v := by
  classical
  unfold pairing Finsupp.sum
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  change v a * w b * f (a - b) = -(w b * v a * f (b - a))
  rw [← neg_sub b a, hf, mul_neg, mul_comm (v a)]

lemma sum_shift (a : A) (v : Vec A) (g : A → K → K) :
    (shift a v).sum g = v.sum (fun i x => g (a + i) x) := by
  classical
  symm
  apply Finset.sum_bij (fun i _ => a + i)
  · intro i hi
    simpa [Finsupp.mem_support_iff] using hi
  · exact fun _ _ _ _ h => add_left_cancel h
  · intro j hj
    exact ⟨-a + j, by simpa [Finsupp.mem_support_iff] using hj, by simp⟩
  · intro i hi
    simp

lemma pairing_inv (f : A → K) (a : A) (v w : Vec A) :
    pairing f (shift a v) (shift a w) = pairing f v w := by
  simp [pairing, sum_shift]

def formOfOdd (f : A → K) (hf : ∀ a, f (-a) = -f a) : Form A where
  b :=
    { toFun := fun v => {
        toFun := pairing f v
        map_zero' := by simp [pairing]
        map_add' := pairing_add_right f v }
      map_zero' := by ext; simp [pairing]
      map_add' := by
        intro v w
        ext z
        exact pairing_add_left _ _ _ _ }
  alt v := by
    change pairing f v v = 0
    have h := (eq_neg_iff_add_eq_zero.mp (pairing_neg f hf v v))
    rw [← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by decide)
  inv := pairing_inv f

end Basis

section Coding

variable {I L : Type u} [LinearOrder I]
abbrev Gamma (I : Type u) := I →₀ ℤ
abbrev Code (L : Type u) := Option (Finset L × List (Finset L × ℤ) × ℕ)

def tag (ρ : I → Set L) (D : Finset L) (x : I) : Finset L := by
  classical
  exact D.filter (fun t => t ∈ ρ x)

def signAt (d : Gamma I) (y : I) : ℤ :=
  if 0 < d y then 1 else if d y < 0 then -1 else 0

lemma signAt_neg (d : Gamma I) (y : I) : signAt (-d) y = -signAt d y := by
  simp only [signAt, Finsupp.neg_apply]
  split_ifs <;> omega

def patternList (ρ : I → Set L) (D : Finset L) (d : Gamma I) (y : I) :
    List (Finset L × ℤ) :=
  (d.support.sort (· ≤ ·)).map (fun x => (tag ρ D x, signAt d y * d x))

lemma pattern_neg (ρ : I → Set L) (D : Finset L) (d : Gamma I) (y : I) :
    patternList ρ D (-d) y = patternList ρ D d y := by
  simp [patternList, signAt_neg]

def contribution (ρ : I → Set L) (d : Gamma I) (x y : I) (r : Code L) : K := by
  classical
  exact match r with
  | none => 0
  | some (D, P, k) =>
    if x < y ∧ (d.support.filter (· < x)).card = k ∧ patternList ρ D d y = P
    then (signAt d y : K) else 0

lemma contribution_neg (ρ : I → Set L) (d : Gamma I) (x y : I) (r : Code L) :
    contribution ρ (-d) x y r = -contribution ρ d x y r := by
  classical
  rcases r with _ | ⟨D, P, k⟩
  · simp [contribution]
  · simp only [contribution, Finsupp.support_neg, pattern_neg, signAt_neg, Int.cast_neg]
    split <;> simp

def readCode (ρ : I → Set L) (c : I → I → Code L) (d : Gamma I) : K :=
  if h : d.support.Nonempty then
    let y := d.support.max' h
    ∑ x ∈ d.support, contribution ρ d x y (c x y)
  else 0

lemma readCode_odd (ρ : I → Set L) (c : I → I → Code L) (d : Gamma I) :
    readCode ρ c (-d) = -readCode ρ c d := by
  classical
  unfold readCode
  simp only [Finsupp.support_neg, contribution_neg, Finset.sum_neg_distrib]
  split <;> simp

def codedForm (ρ : I → Set L) (c : I → I → Code L) : Form (Gamma I) :=
  formOfOdd (readCode ρ c) (readCode_odd ρ c)

def StrongColor {R : Type u} (c : I → I → R) : Prop :=
  ∀ (𝒜 : Set (Finset I)), #I ≤ #𝒜 → (∀ A ∈ 𝒜, A.Nonempty) →
    (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Disjoint A B) →
    ∀ r : R, ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∀ a ∈ A, ∀ b ∈ B, a < b ∧ c a b = r

lemma StrongColor.map {R S : Type u} {c : I → I → R} (hc : StrongColor c)
    {f : R → S} (hf : Function.Surjective f) :
    StrongColor (fun a b => f (c a b)) := by
  intro 𝒜 hs hn hd s
  obtain ⟨r, rfl⟩ := hf s
  obtain ⟨A, ha, B, hb, h⟩ := hc 𝒜 hs hn hd r
  refine ⟨A, ha, B, hb, ?_⟩
  intro a ha' b hb'
  exact ⟨(h a ha' b hb').1, congrArg f (h a ha' b hb').2⟩

lemma separate_tags (ρ : I → Set L) (hρ : Function.Injective ρ) (S : Finset I) :
    ∃ D : Finset L, Set.InjOn (tag ρ D) S := by
  classical
  have h : ∀ x : I, ∀ y : I, x ≠ y →
      ∃ z : L, ¬ (z ∈ ρ x ↔ z ∈ ρ y) := by
    intro x y hn
    by_contra! he
    exact hn (hρ (Set.ext he))
  let sep := fun x y => if hxy : x ≠ y then {(h x y hxy).choose} else (∅ : Finset L)
  let D := S.biUnion (fun x => S.biUnion (sep x))
  refine ⟨D, ?_⟩
  intro x hx y hy he
  by_contra hn
  let z := (h x y hn).choose
  have hz : z ∈ D := Finset.mem_biUnion.mpr ⟨x, hx,
    Finset.mem_biUnion.mpr ⟨y, hy, by simp [sep, hn, z]⟩⟩
  have ht : z ∈ tag ρ D x ↔ z ∈ tag ρ D y := by rw [he]
  exact (h x y hn).choose_spec (by simpa [tag, hz] using ht)

end Coding

section Patterns

variable {I L : Type u} [LinearOrder I]

def Orth (F : Form A) (h : A) (X : Set (Vec A)) : Prop :=
  ∀ v ∈ X, ∀ w ∈ X, F.b (shift h v) w = 0

lemma shift_sub (a : A) (v w : Vec A) :
    shift a (v - w) = shift a v - shift a w := by
  ext
  simp

lemma Orth.sub {F : Form A} {h : A} {X : Set (Vec A)} (H : Orth F h X)
    {v₁ v₂ w₁ w₂ : Vec A} (h₁ : v₁ ∈ X) (h₂ : v₂ ∈ X)
    (h₃ : w₁ ∈ X) (h₄ : w₂ ∈ X) :
    F.b (shift h (v₁ - v₂)) (w₁ - w₂) = 0 := by
  simp [shift_sub, map_sub, H _ h₁ _ h₃, H _ h₁ _ h₄, H _ h₂ _ h₃, H _ h₂ _ h₄]

lemma pair_single (f : A → K) (hf : ∀ a, f (-a) = -f a) (h a b : A) (x y : K) :
    (formOfOdd f hf).b (shift h (Finsupp.single a x)) (Finsupp.single b y) =
      x * y * f (h + a - b) := by
  classical
  change pairing f _ _ = _
  rw [pairing, sum_shift]
  simp [Finsupp.sum_single_index]

lemma pair_expansion {J : Type*} (f : A → K) (hf : ∀ a, f (-a) = -f a)
    (h : A) (T : Finset J) (μ : J → K) (p q : J → A) :
    (formOfOdd f hf).b
        (shift h (∑ i ∈ T, Finsupp.single (p i) (μ i)))
        (∑ j ∈ T, Finsupp.single (q j) (μ j)) =
      ∑ i ∈ T, ∑ j ∈ T, μ i * μ j * f (h + p i - q j) := by
  classical
  let S : Vec A →+ Vec A := ⟨⟨shift h, shift_zero h⟩, shift_add h⟩
  let w : Vec A := ∑ j ∈ T, Finsupp.single (q j) (μ j)
  let E : Vec A →+ K := {
    toFun := fun v => (formOfOdd f hf).b v w
    map_zero' := by simp
    map_add' := by intros; simp }
  change E (S (∑ i ∈ T, Finsupp.single (p i) (μ i))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (formOfOdd f hf).b (shift h (Finsupp.single (p i) (μ i)))
    (∑ j ∈ T, Finsupp.single (q j) (μ j)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => pair_single f hf _ _ _ _ _

def Before (P Q : Finset I) : Prop := ∀ x ∈ P, ∀ y ∈ Q, x < y

def Cross (ρ : I → Set L) (P : Finset I) (d : Gamma I) (r : Code L) : K :=
  if h : d.support.Nonempty then
    ∑ x ∈ d.support.filter (· ∈ P), contribution ρ d x (d.support.max' h) r
  else 0

def Rest (ρ : I → Set L) (c : I → I → Code L) (P : Finset I) (d : Gamma I) : K :=
  if h : d.support.Nonempty then
    let y := d.support.max' h
    ∑ x ∈ d.support.filter (· ∉ P), contribution ρ d x y (c x y)
  else 0

lemma readCode_split (ρ : I → Set L) (c : I → I → Code L) (P Q : Finset I)
    (d : Gamma I) (hlast : ∀ h : d.support.Nonempty, d.support.max' h ∈ Q)
    (r : Code L) (hc : ∀ x ∈ P, ∀ y ∈ Q, c x y = r) :
    readCode ρ c d = Rest ρ c P d + Cross ρ P d r := by
  classical
  unfold readCode Rest Cross
  by_cases h : d.support.Nonempty
  · simp only [dif_pos h]
    rw [add_comm, ← Finset.sum_filter_add_sum_filter_not (s := d.support)
      (p := fun x => x ∈ P) (f := fun x => contribution ρ d x (d.support.max' h)
        (c x (d.support.max' h)))]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hc _ (Finset.mem_filter.mp hi).2 _ (hlast h)]
  · simp [h]

lemma cross_none (ρ : I → Set L) (P : Finset I) (d : Gamma I) :
    Cross ρ P d none = 0 := by
  unfold Cross
  split <;> simp [contribution]

end Patterns

section Blocks

variable {I L : Type u} [LinearOrder I]

structure Frame (ρ : I → Set L) (c : I → I → Code L)
    (h : Gamma I) (X : Set (Vec (Gamma I))) where
  blocks : Set (Finset I)
  many : #I ≤ #blocks
  nonempty : ∀ P ∈ blocks, P.Nonempty
  disjoint : ∀ P ∈ blocks, ∀ Q ∈ blocks, P ≠ Q → Disjoint P Q
  n : ℕ
  coeff : Fin n → K
  nz : ∀ i, coeff i ≠ 0
  pt : Finset I → Fin n → Gamma I
  sub : ∀ P ∈ blocks, ∃ v ∈ X, ∃ w ∈ X, v - w =
    ∑ i, Finsupp.single (pt P i) (coeff i)
  last : ∀ P ∈ blocks, ∀ Q ∈ blocks, Before P Q → ∀ i j,
    ∀ e : (h + pt P i - pt Q j).support.Nonempty,
      (h + pt P i - pt Q j).support.max' e ∈ Q
  fixed : Fin n → Fin n → K
  same : ∀ P ∈ blocks, ∀ Q ∈ blocks, Before P Q → ∀ i j,
    Rest ρ c P (h + pt P i - pt Q j) = fixed i j

namespace Frame

variable {ρ : I → Set L} {c : I → I → Code L} {h : Gamma I}
  {X : Set (Vec (Gamma I))} (B : Frame ρ c h X)

def base : K := ∑ i, ∑ j, B.coeff i * B.coeff j * B.fixed i j

def val (P Q : Finset I) (r : Code L) (i j : Fin B.n) : K :=
  Cross ρ P (h + B.pt P i - B.pt Q j) r

def survivor : Prop :=
  ∃ (r : Code L) (a b : Fin B.n), ∀ P ∈ B.blocks, ∀ Q ∈ B.blocks, Before P Q →
    B.val P Q r a b ≠ 0 ∧
    ∀ i j, B.val P Q r i j ≠ 0 → i = a ∧ j = b

lemma fixed_zero (H : Orth (codedForm ρ c) h X) (hc : StrongColor c)
    (r : Code L) :
    ∃ P ∈ B.blocks, ∃ Q ∈ B.blocks, Before P Q ∧
      B.base + (∑ i, ∑ j, B.coeff i * B.coeff j * B.val P Q r i j) = 0 := by
  obtain ⟨P, hp, Q, hq, he⟩ := hc B.blocks B.many B.nonempty B.disjoint r
  have hb : Before P Q := fun x hx y hy => (he x hx y hy).1
  refine ⟨P, hp, Q, hq, hb, ?_⟩
  obtain ⟨v, hv, w, hw, ep⟩ := B.sub P hp
  obtain ⟨x, hx, y, hy, eq⟩ := B.sub Q hq
  have e := H.sub hv hw hx hy
  unfold codedForm at e
  rw [ep, eq, pair_expansion] at e
  rw [← e]
  unfold base
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [readCode_split ρ c P Q _ (B.last P hp Q hq hb i j) r
    (fun a ha b hb' => (he a ha b hb').2), B.same P hp Q hq hb, mul_add]
  rfl

lemma contradiction (H : Orth (codedForm ρ c) h X) (hc : StrongColor c)
    (hs : B.survivor) : False := by
  obtain ⟨P, hp, Q, hq, hb, he⟩ := B.fixed_zero H hc none
  have h₀ : B.base = 0 := by simpa [val, cross_none] using he
  obtain ⟨r, a, b, hr⟩ := hs
  obtain ⟨S, hs, T, ht, hst, hsum⟩ := B.fixed_zero H hc r
  obtain ⟨hn, hu⟩ := hr S hs T ht hst
  rw [h₀, zero_add, Finset.sum_eq_single a] at hsum
  · rw [Finset.sum_eq_single b] at hsum
    · exact (mul_ne_zero (mul_ne_zero (B.nz a) (B.nz b)) hn) hsum
    · intro j hj hjb
      have heq : B.val S T r a j = 0 := by
        by_contra ha
        exact hjb (hu _ _ ha).2
      rw [heq, mul_zero]
    · simp
  · intro i hi hia
    apply Finset.sum_eq_zero
    intro j hj
    have heq : B.val S T r i j = 0 := by
      by_contra ha
      exact hia (hu _ _ ha).1
    rw [heq, mul_zero]
  · simp

end Frame
end Blocks

section Extremes

variable {I L : Type u} [LinearOrder I] {ρ : I → Set L} {c : I → I → Code L}
  {h : Gamma I} {X : Set (Vec (Gamma I))} (B : Frame ρ c h X)

def Frame.matched : Prop :=
  ∃ (a : Fin B.n → ℤ) (b : Fin B.n → List ℤ) (w : ℤ),
    Nonempty (Fin B.n) ∧ 0 < w ∧
    (∀ i j, a i = a j → b i = b j → i = j) ∧
    ∀ i j, b i = b j → ∃ r : Code L,
      ∀ P ∈ B.blocks, ∀ Q ∈ B.blocks, Before P Q →
        B.val P Q r i j ≠ 0 ∧
        ∀ x y, B.val P Q r x y ≠ 0 → b x = b y ∧
          ((b x = b i ∧ w + a x - a y = w + a i - a j) ∨
            w + a x - a y = -(w + a i - a j))

lemma Frame.survive (hm : B.matched) : B.survivor := by
  classical
  obtain ⟨a, b, w, ⟨z⟩, hw, hin, ht⟩ := hm
  let D : Finset (Fin B.n × Fin B.n) := Finset.univ.filter (fun p => b p.1 = b p.2)
  have hd : D.Nonempty := ⟨(z,z), by simp [D]⟩
  obtain ⟨⟨i,j⟩, hij, hmax⟩ := D.exists_max_image (fun p => a p.1 - a p.2) hd
  have he : b i = b j := (Finset.mem_filter.mp hij).2
  have hup (x y : Fin B.n) (hxy : b x = b y) : a x - a y ≤ a i - a j :=
    hmax (x,y) (by simp [D, hxy])
  obtain ⟨r, hr⟩ := ht i j he
  refine ⟨r, i, j, ?_⟩
  intro P hp Q hq hbefore
  obtain ⟨hn, htest⟩ := hr P hp Q hq hbefore
  refine ⟨hn, ?_⟩
  intro x y hxy
  obtain ⟨hb, (⟨hbi, heq⟩ | hneg)⟩ := htest x y hxy
  · have h₁ := hup x j (hbi.trans he)
    have h₂ := hup i y (hbi.symm.trans hb)
    exact ⟨hin x i (by omega) hbi, hin y j (by omega) (hb.symm.trans (hbi.trans he))⟩
  · have hm := hup y x hb.symm
    omega

end Extremes

section CardinalBounds

lemma prod_bound {X Y : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hx : #X ≤ κ) (hy : #Y ≤ κ) : #(X × Y) ≤ κ := by
  rw [mk_prod]
  simpa using (mul_le_mul' hx hy).trans (Cardinal.mul_eq_self hκ).le

lemma mk_sparse {I : Type u} {R : Type} [Zero R] [Countable R] [Nontrivial R]
    (hi : ℵ₀ ≤ #I) : #(I →₀ R) = #I := by
  classical
  apply le_antisymm
  · let p := fun v : I →₀ R =>
      v.support.image (fun i => (i, ULift.up.{u} (v i)))
    have he (v : I →₀ R) (i : I) (r : R) :
        (i, ULift.up.{u} r) ∈ p v ↔ v i ≠ 0 ∧ v i = r := by
      simp [p, Finsupp.mem_support_iff]
    have hin : Function.Injective p := by
      intro v w h
      ext i
      by_cases hv : v i = 0
      · by_contra hn
        have hw : w i ≠ 0 := by simpa [hv, ne_comm] using hn
        have hm := (he w i (w i)).mpr ⟨hw, rfl⟩
        rw [← h] at hm
        exact (he v i (w i) |>.mp hm).1 hv
      · have hm := (he v i (v i)).mpr ⟨hv, rfl⟩
        rw [h] at hm
        exact ((he w i (v i)).mp hm).2.symm
    apply (mk_le_of_injective hin).trans
    letI : Infinite I := Cardinal.infinite_iff.mpr hi
    haveI : Nonempty (ULift.{u} R) := ⟨⟨0⟩⟩
    rw [mk_finset_of_infinite]
    exact prod_bound hi le_rfl (Cardinal.mk_le_aleph0.trans hi)
  · obtain ⟨r, hr⟩ := exists_ne (0 : R)
    apply mk_le_of_injective (f := fun i : I => Finsupp.single i r)
    intro i j h
    by_contra hn
    have e := DFunLike.congr_fun h i
    simp [Finsupp.single_apply, hn, Ne.symm hn, hr] at e

lemma Elt.card (hA : ℵ₀ ≤ #A) : #(Elt F) = #A := by
  let f : Elt F → Vec A × ULift.{u} K × A := fun x => (x.v, ⟨x.z⟩, x.a)
  have hin : Function.Injective f := by
    intro x y h
    simp [f] at h
    exact Elt.ext h.1 h.2.1 h.2.2
  refine le_antisymm ((mk_le_of_injective hin).trans ?_) (mk_le_of_injective (Elt.s_inj F))
  exact prod_bound hA (mk_sparse hA).le
    (prod_bound hA (Cardinal.mk_le_aleph0.trans hA) le_rfl)

end CardinalBounds


def Initial (I : Type u) [LinearOrder I] : Prop :=
  WellFoundedLT I ∧ ∀ i : I, #(Set.Iio i) < #I

def CheckpointColor : Prop :=
  ∃ (I L : Type u) (ord : LinearOrder I) (o : I) (ρ : I → Set L)
    (c : I → I → Code L), #I = aleph 2 ∧ #L = aleph 1 ∧
      (∀ i, o ≤ i) ∧ Initial I ∧ Function.Injective ρ ∧ StrongColor c

def CheckpointBlocks : Prop :=
  ∀ (I L : Type u) [LinearOrder I] (o : I) (ρ : I → Set L) (c : I → I → Code L),
    #I = aleph 2 → #L = aleph 1 → (∀ i, o ≤ i) → Initial I → Function.Injective ρ →
    ∀ X : Set (Vec (Gamma I)), #I ≤ #X →
      ∃ B : Frame ρ c (Finsupp.single o 1) X, B.matched

lemma coded_property (hb : CheckpointBlocks.{u})
    {I L : Type u} [LinearOrder I] (o : I) (ρ : I → Set L) (c : I → I → Code L)
    (hi : #I = aleph 2) (hl : #L = aleph 1) (ho : ∀ i, o ≤ i) (hor : Initial I)
    (hρ : Function.Injective ρ) (hc : StrongColor c) :
    PropertyP (codedForm ρ c) (Finsupp.single o 1) := by
  intro X hx
  by_contra! hn
  have hI : ℵ₀ ≤ #I := by rw [hi]; exact aleph0_le_aleph _
  obtain ⟨B, hs⟩ := hb I L o ρ c hi hl ho hor hρ X ((mk_sparse hI).ge.trans hx)
  exact B.contradiction hn hc (B.survive hs)

theorem not_main_of_color (hc : CheckpointColor.{u}) (hb : CheckpointBlocks.{u}) :
    ¬ (type_of% @OMA.S_mo_114688.main.{u}) := by
  obtain ⟨I, L, ord, o, ρ, c, hi, hl, ho, hor, hρ, hs⟩ := hc
  have hI : ℵ₀ < #I := by
    rw [hi, ← aleph_zero]
    exact aleph_lt_aleph.mpr (by norm_num)
  have hA : ℵ₀ < #(Gamma I) := hI.trans_eq (mk_sparse hI.le).symm
  exact disproof_of_form (codedForm ρ c) hA (coded_property hb o ρ c hi hl ho hor hρ hs)

section Walks

variable {L : Type u} [LinearOrder L]
abbrev Step (L : Type u) := L × L

def labels (U : List (Step L)) := (U.map Prod.fst).toFinset

@[simp] lemma labels_nil : labels ([] : List (Step L)) = ∅ := by simp [labels]

@[simp] lemma labels_cons (z q : L) (l : List (Step L)) :
    labels ((z, q) :: l) = insert z (labels l) := by simp [labels]

def score (e : L → L → ℕ) (p : Finset L) (q : L) : ℕ := p.sup (e q)

lemma score_le (e : L → L → ℕ) (p : Finset L) (q : L) (n : ℕ) :
    score e p q ≤ n ↔ ∀ z ∈ p, e q z ≤ n := by
  exact Finset.sup_le_iff

lemma score_mem (e : L → L → ℕ) (p : Finset L) (q z : L) (hz : z ∈ p) :
    e q z ≤ score e p q := Finset.le_sup (f := e q) hz

def runWalk (e : L → L → ℕ) (base : L) (p : Finset L) :
    List (Step L) → ℕ × L
  | [] => (0, base)
  | (z,q) :: l =>
    let f := runWalk e base (insert z p) l
    if f.1 ≤ score e p q then (score e p q, z) else f

lemma runWalk_bound (e : L → L → ℕ) (base : L) (p : Finset L)
    (l : List (Step L)) (n : ℕ)
    (h : ∀ s ∈ l, ∀ z ∈ p ∪ labels l, e s.2 z ≤ n) :
    (runWalk e base p l).1 ≤ n := by
  induction l generalizing p with
  | nil => simp [runWalk]
  | cons s l ih =>
    rcases s with ⟨z, q⟩
    have hs : score e p q ≤ n :=
      (score_le _ _ _ _).mpr fun t ht => h (z,q) (by simp) t (Finset.mem_union_left _ ht)
    have ht : (runWalk e base (insert z p) l).1 ≤ n := by
      apply ih
      intro a ha t ht
      apply h a (by simp [ha]) t
      simp only [labels_cons, Finset.mem_union, Finset.mem_insert] at ht ⊢
      tauto
    rw [runWalk]
    split <;> assumption

lemma runWalk_append (e : L → L → ℕ) (base : L) (p : Finset L)
    (u l : List (Step L)) (n : ℕ)
    (h : ∀ s ∈ u, ∀ z ∈ p ∪ labels u, e s.2 z ≤ n)
    (hh : n < (runWalk e base (p ∪ labels u) l).1) :
    runWalk e base p (u ++ l) = runWalk e base (p ∪ labels u) l := by
  induction u generalizing p with
  | nil => simp
  | cons s u ih =>
    rcases s with ⟨z,q⟩
    have he : p ∪ labels ((z,q) :: u) = insert z p ∪ labels u := by
      ext x
      simp
    rw [he] at hh ⊢
    have hs : score e p q ≤ n :=
      (score_le _ _ _ _).mpr fun t ht => h (z,q) (by simp) t (Finset.mem_union_left _ ht)
    have ht : ∀ a ∈ u, ∀ t ∈ insert z p ∪ labels u, e a.2 t ≤ n := by
      intro a ha t ht
      apply h a (by simp [ha]) t
      rwa [he]
    rw [List.cons_append, runWalk, ih (insert z p) ht hh, if_neg (hs.trans_lt hh).not_ge]

lemma first_max (e : L → L → ℕ) (base r I : L) (u l : List (Step L)) (k : ℕ)
    (upper : ∀ s ∈ u, ∀ z ∈ labels u, e s.2 z ≤ k)
    (lower : ∀ s ∈ l, ∀ z ∈ insert r (labels l), e s.2 z ≤ k)
    (exception : ∀ s ∈ l, ∀ z ∈ labels u, e s.2 z ≤ k ∨ e s.2 z = e I z)
    (peak : ∃ z ∈ labels u, k < e I z) :
    (runWalk e base ∅ (u ++ (r,I) :: l)).2 = r := by
  obtain ⟨t, ht, hk⟩ := peak
  have hq := hk.trans_le (score_mem e _ I t ht)
  have hl : (runWalk e base (insert r (labels u)) l).1 ≤ score e (labels u) I := by
    apply runWalk_bound
    intro s hs z hz
    by_cases h : z ∈ labels u
    · rcases exception s hs z h with hb | he
      · exact hb.trans hq.le
      · rw [he]
        exact score_mem e _ _ z h
    · apply le_trans _ hq.le
      apply lower s hs z
      simp only [Finset.mem_union, Finset.mem_insert] at hz ⊢
      tauto
  have hv : runWalk e base (∅ ∪ labels u) ((r,I) :: l) = (score e (labels u) I, r) := by
    rw [Finset.empty_union, runWalk, if_pos hl]
  rw [runWalk_append e base ∅ u _ k (by simpa using upper) (by rw [hv]; exact hq), hv]

end Walks

section Selection

variable {L I : Type u} [LinearOrder L] [LinearOrder I]

structure Configuration (path : I → I → List (Step L))
    (e : L → L → ℕ) (𝒜 : Set (Finset I)) (r : L) where
  low : Finset I
  high : ℕ → Finset I
  lo : low ∈ 𝒜
  hi : ∀ n, high n ∈ 𝒜
  sep : ∀ n, Before low (high n)
  U : ℕ → I → List (Step L)
  q : I → L
  tail : I → List (Step L)
  decomp : ∀ n, ∀ a ∈ low, ∀ b ∈ high n,
    path a b = U n b ++ (r,q a) :: tail a
  t : ℕ → L
  inj : Function.Injective t
  seen : ∀ n, ∀ b ∈ high n, t n ∈ labels (U n b)
  big : ∀ a ∈ low, ∀ n, ∀ b ∈ high n, ∀ z ∈ labels (U n b), z < q a
  M : ℕ
  bound : ∀ n, ∀ b ∈ high n, ∀ s ∈ U n b, ∀ z ∈ labels (U n b), e s.2 z ≤ M

structure Numbering (e : L → L → ℕ) : Prop where
  finite : ∀ q k, {z | z < q ∧ e q z ≤ k}.Finite
  agree : ∀ i j, {z | z < i ∧ e j z ≠ e i z ∧ e j z ≠ 0}.Finite

lemma bounded_on_finset {X : Type*} (S : Finset X) (f : X → ℕ) :
    ∃ k, ∀ x ∈ S, f x ≤ k := ⟨S.sup f, fun _ h => Finset.le_sup h⟩

lemma uniform_bound {X : Type*} (S : Finset X) (p : X → ℕ → Prop)
    (h : ∀ x, ∃ k, p x k) (hm : ∀ x i j, i ≤ j → p x i → p x j) :
    ∃ k, ∀ x ∈ S, p x k := by
  choose f hf using h
  exact ⟨S.sup f, fun x hx => hm x _ _ (Finset.le_sup hx) (hf x)⟩

lemma config_color {e : L → L → ℕ} {path : I → I → List (Step L)}
    {𝒜 : Set (Finset I)} {r : L} (N : Numbering e)
    (B : Configuration path e 𝒜 r) (base : L) :
    ∃ n, ∀ a ∈ B.low, ∀ b ∈ B.high n, (runWalk e base ∅ (path a b)).2 = r := by
  classical
  let ok := fun a k => ∀ s ∈ B.tail a,
    (∀ z ∈ insert r (labels (B.tail a)), e s.2 z ≤ k) ∧
    (∀ z < B.q a, e s.2 z ≤ k ∨ e s.2 z = e (B.q a) z)
  have one (a : I) : ∃ k, ok a k := by
    let P := fun (s : Step L) k =>
      (∀ z ∈ insert r (labels (B.tail a)), e s.2 z ≤ k) ∧
      (∀ z < B.q a, e s.2 z ≤ k ∨ e s.2 z = e (B.q a) z)
    have hs (s : Step L) : ∃ k, P s k := by
      let D := (N.agree (B.q a) s.2).toFinset
      obtain ⟨k, hk⟩ := bounded_on_finset (insert r (labels (B.tail a)) ∪ D) (e s.2)
      refine ⟨k, fun z hz => hk z (Finset.mem_union_left _ hz), ?_⟩
      intro z hz
      by_cases he : e s.2 z = e (B.q a) z
      · exact Or.inr he
      left
      by_cases he' : e s.2 z = 0
      · simp [he']
      · exact hk z (Finset.mem_union_right _ (by simpa [D] using And.intro hz (And.intro he he')))
    obtain ⟨k, hk⟩ := uniform_bound (B.tail a).toFinset P hs (by
      intro s i j hij h
      exact ⟨fun z hz => (h.1 z hz).trans hij,
        fun z hz => (h.2 z hz).imp_left fun he => he.trans hij⟩)
    exact ⟨k, fun s hs' => hk s (List.mem_toFinset.mpr hs')⟩
  obtain ⟨k, hk⟩ := uniform_bound B.low ok one (by
    intro a i j hij h s hs
    exact ⟨fun z hz => ((h s hs).1 z hz).trans hij,
      fun z hz => ((h s hs).2 z hz).imp_left fun he => he.trans hij⟩)
  let K' := max B.M k
  have hbad : (⋃ a ∈ B.low, {z | z < B.q a ∧ e (B.q a) z ≤ K'}).Finite :=
    B.low.finite_toSet.biUnion (fun a _ => N.finite _ _)
  obtain ⟨n, hn⟩ := (hbad.preimage B.inj.injOn).exists_notMem
  refine ⟨n, ?_⟩
  intro a ha b hb
  rw [B.decomp n a ha b hb]
  apply first_max _ _ _ _ _ _ K'
  · exact fun s hs z hz => (B.bound n b hb s hs z hz).trans (le_max_left _ _)
  · exact fun s hs z hz => ((hk a ha s hs).1 z hz).trans (le_max_right _ _)
  · intro s hs z hz
    exact ((hk a ha s hs).2 z (B.big a ha n b hb z hz)).imp_left
      fun he => he.trans (le_max_right _ _)
  · refine ⟨B.t n, B.seen n b hb, ?_⟩
    by_contra! he
    exact hn (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr
      ⟨ha, B.big a ha n b hb _ (B.seen n b hb), he⟩⟩)

def GoodPaths (path : I → I → List (Step L)) (e : L → L → ℕ) : Prop :=
  ∀ (𝒜 : Set (Finset I)), #I ≤ #𝒜 → (∀ A ∈ 𝒜, A.Nonempty) →
    (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Disjoint A B) →
    ∀ r : L, Nonempty (Configuration path e 𝒜 r)

lemma color_from_paths (path : I → I → List (Step L)) (e : L → L → ℕ)
    (hp : GoodPaths path e) (hn : Numbering e) (base : L) :
    StrongColor (fun a b => (runWalk e base ∅ (path a b)).2) := by
  intro 𝒜 hs hne hd r
  obtain ⟨B⟩ := hp 𝒜 hs hne hd r
  obtain ⟨n, h⟩ := config_color hn B base
  exact ⟨B.low, B.lo, B.high n, B.hi n, fun a ha b hb =>
    ⟨B.sep n a ha b hb, h a ha b hb⟩⟩

end Selection

section Codes

lemma countable_factor {X : Type u} {Y : Type} [Countable Y] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hx : #X ≤ κ) : #(X × Y) ≤ κ := by
  let f : X × Y → X × ULift.{u} Y := fun p => (p.1, ⟨p.2⟩)
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ he
    simpa [f] using he
  exact (mk_le_of_injective hi).trans (prod_bound hκ hx (mk_le_aleph0.trans hκ))

lemma codes_small (L : Type u) (hl : ℵ₀ ≤ #L) : #(Code L) ≤ #L := by
  classical
  letI : Infinite L := Cardinal.infinite_iff.mpr hl
  have lists (X : Type u) [Nonempty X] (hx : #X ≤ #L) : #(List X) ≤ #L := by
    rw [mk_list_eq_max]
    exact max_le hl hx
  have hf : #(Finset L) ≤ #L := (mk_finset_of_infinite L).le
  let T := Finset L × List (Finset L × ℤ) × ℕ
  have ht : #T ≤ #L :=
    prod_bound hl hf (countable_factor hl (lists _ (countable_factor hl hf)))
  have h : Function.Surjective (List.head? : List T → Option T) := by
    rintro (_ | t)
    · exact ⟨[], rfl⟩
    · exact ⟨[t], rfl⟩
  exact (mk_le_of_surjective h).trans (lists T ht)

lemma code_decoder (L : Type u) (hl : ℵ₀ ≤ #L) :
    ∃ dec : L → Code L, Function.Surjective dec := by
  obtain ⟨f⟩ : Nonempty (Code L ↪ L) := codes_small L hl
  exact ⟨Function.invFun f, (Function.leftInverse_invFun f.injective).surjective⟩

lemma tags_exist (I L : Type u) (hi : #I = aleph 2) (hl : #L = aleph 1) :
    ∃ ρ : I → Set L, Function.Injective ρ := by
  have h : #I ≤ #(Set L) := by
    rw [hi, mk_set, hl, show (2 : Ordinal.{u}) = Order.succ 1 by
      rw [Order.succ_eq_add_one, one_add_one_eq_two], aleph_succ]
    exact Order.succ_le_of_lt (Cardinal.cantor _)
  obtain ⟨f⟩ : Nonempty (I ↪ Set L) := h
  exact ⟨f, f.injective⟩

end Codes

def CheckpointWalks : Prop :=
  ∃ (I L : Type u) (iord : LinearOrder I) (lord : LinearOrder L)
    (o : I) (base : L)
    (e : L → L → ℕ) (path : I → I → List (Step L)),
    #I = aleph 2 ∧ #L = aleph 1 ∧ (∀ i, o ≤ i) ∧ Initial I ∧ Numbering e ∧ GoodPaths path e

theorem color_of_walks (hw : CheckpointWalks.{u}) : CheckpointColor.{u} := by
  obtain ⟨I, L, oi, ol, o, base, e, path, hi, hl, ho, hor, hn, hp⟩ := hw
  obtain ⟨ρ, hr⟩ := tags_exist I L hi hl
  obtain ⟨dec, hs⟩ := code_decoder L (by rw [hl]; exact aleph0_le_aleph _)
  exact ⟨I, L, oi, o, ρ, _, hi, hl, ho, hor, hr, (color_from_paths path e hp hn base).map hs⟩

theorem not_main_from_walks (hw : CheckpointWalks.{u}) (hb : CheckpointBlocks.{u}) :
    ¬ (type_of% @OMA.S_mo_114688.main.{u}) :=
  not_main_of_color (color_of_walks hw) hb

section Stationary

variable {I L : Type u} [LinearOrder I] [LinearOrder L]

def Blocks (S : Set (Finset I)) : Prop :=
  #I ≤ #S ∧ (∀ A ∈ S, A.Nonempty) ∧
    ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B

structure StableWalk (path : I → I → List (Step L)) where
  S : L → Set I
  bound : ∀ f : L → I, ∃ i, ∀ t, f t ≤ i
  press : ∀ (t : L) (f : I → I), (∀ x ∈ S t, f x < x) →
    ∃ c, ∀ i, ∃ x ∈ S t, i < x ∧ f x = c
  above : ∀ 𝒜, Blocks 𝒜 → ∀ x : I, ∃ D ∈ 𝒜, ∀ b ∈ D, x < b
  closure : ∀ 𝒜, Blocks 𝒜 → ∀ (r : L) (i : I), ∃ δ ∈ S r, i < δ ∧
    ∀ y < δ, ∃ A ∈ 𝒜, ∀ a ∈ A, y < a ∧ a < δ
  cf : ∀ r, ∀ δ ∈ S r, ∀ f : ℕ → I, (∀ n, f n < δ) → ∃ c < δ, ∀ n, f n ≤ c
  first : I → I → L
  tail : I → I → List (Step L)
  lead : ∀ r, ∀ δ ∈ S r, ∀ a < δ,
    path a δ = (r, first δ a) :: tail δ a
  large : ∀ r, ∀ δ ∈ S r, ∀ Z : Finset L, ∃ c < δ,
    ∀ a, c < a → a < δ → ∀ z ∈ Z, z < first δ a
  stable : ∀ r, ∀ δ ∈ S r, ∀ D : Finset I, (∀ b ∈ D, δ < b) →
    ∃ c < δ, ∀ a, c < a → a < δ → ∀ b ∈ D,
      path a b = path δ b ++ path a δ

lemma infinite_fiber (hl : ℵ₀ < #L) (g : L → ℕ) :
    ∃ m : ℕ, ∃ t : ℕ → L, Function.Injective t ∧ ∀ n, g (t n) = m := by
  classical
  by_cases h : ∀ m : ℕ, {x | g x = m}.Finite
  · have hc : (Set.univ : Set L).Countable := by
      apply (Set.countable_iUnion (fun m => (h m).countable)).mono
      exact fun x _ => Set.mem_iUnion.mpr ⟨g x, rfl⟩
    haveI : Countable L := Set.countable_univ_iff.mp hc
    exact False.elim (hl.not_ge mk_le_aleph0)
  obtain ⟨m, hm⟩ := not_forall.mp h
  let s := {x | g x = m}
  haveI : Infinite s := by
    exact ⟨fun hf => hm (Set.finite_coe_iff.mp hf)⟩
  let t : ℕ ↪ s := Infinite.natEmbedding s
  exact ⟨m, fun n => t n, fun _ _ he => t.injective (Subtype.ext he), fun n => (t n).property⟩

lemma StableWalk.upper {path : I → I → List (Step L)} (W : StableWalk path)
    (𝒜 : Set (Finset I)) (ha : Blocks 𝒜) (r : L) :
    ∃ δ ∈ W.S r,
      (∀ y < δ, ∃ A ∈ 𝒜, ∀ a ∈ A, y < a ∧ a < δ) ∧
      ∀ t : L, ∃ D ∈ 𝒜, ∀ b ∈ D, δ < b ∧ t ∈ labels (path δ b) := by
  classical
  choose D hD haD using W.above 𝒜 ha
  have st (t : L) (x : I) (hx : x ∈ W.S t) := W.stable t x hx (D x) (haD x)
  let f (t : L) (x : I) := if h : x ∈ W.S t then (st t x h).choose else x
  have spec (t : L) (x : I) (hx : x ∈ W.S t) :
      f t x < x ∧ ∀ a, f t x < a → a < x → ∀ b ∈ D x,
        path a b = path x b ++ path a x := by
    simpa only [f, dif_pos hx] using (st t x hx).choose_spec
  choose c hc using fun t => W.press t (f t) (fun x hx => (spec t x hx).1)
  obtain ⟨i, hi⟩ := W.bound c
  obtain ⟨δ, hd, hid, hlo⟩ := W.closure 𝒜 ha r i
  refine ⟨δ, hd, hlo, ?_⟩
  intro t
  obtain ⟨x, hx, hdx, he⟩ := hc t δ
  have hfd : f t x < δ := by rw [he]; exact (hi t).trans_lt hid
  refine ⟨D x, hD x, ?_⟩
  intro b hb
  refine ⟨hdx.trans (haD x b hb), ?_⟩
  rw [(spec t x hx).2 δ hfd hdx b hb, W.lead t x hx δ hdx]
  simp [labels]

lemma StableWalk.good {path : I → I → List (Step L)} (W : StableWalk path)
    (hl : ℵ₀ < #L) (e : L → L → ℕ) : GoodPaths path e := by
  classical
  intro 𝒜 hs hn hd r
  obtain ⟨δ, hδ, hlo, hhi⟩ := W.upper 𝒜 ⟨hs, hn, hd⟩ r
  choose D hD hpt using hhi
  let Z := fun t => (D t).biUnion (fun b => labels (path δ b))
  let M := fun t => (D t).sup (fun b =>
    (path δ b).toFinset.sup fun s => (labels (path δ b)).sup (e s.2))
  obtain ⟨m, t, ht, hm⟩ := infinite_fiber hl M
  choose c hc hs' using fun n => W.stable r δ hδ (D (t n))
    (fun b hb => (hpt _ b hb).1)
  choose d hd' hg using fun n => W.large r δ hδ (Z (t n))
  obtain ⟨y, hy, hbound⟩ := W.cf r δ hδ (fun n => max (c n) (d n))
    (fun n => max_lt (hc n) (hd' n))
  obtain ⟨A, ha, hA⟩ := hlo y hy
  refine ⟨⟨A, fun n => D (t n), ha, fun n => hD _, ?_, fun _ b => path δ b,
    W.first δ, W.tail δ, ?_, t, ht, ?_, ?_, m, ?_⟩⟩
  · intro n a h b hb
    exact (hA a h).2.trans (hpt _ b hb).1
  · intro n a h b hb
    have hca : c n ≤ y := (le_max_left (c n) (d n)).trans (hbound n)
    rw [hs' n a (hca.trans_lt (hA a h).1) (hA a h).2 b hb, W.lead r δ hδ a (hA a h).2]
  · intro n b hb
    exact (hpt _ b hb).2
  · intro a h n b hb z hz
    have hda : d n ≤ y := (le_max_right (c n) (d n)).trans (hbound n)
    exact hg n a (hda.trans_lt (hA a h).1) (hA a h).2 z
      (Finset.mem_biUnion.mpr ⟨b, hb, hz⟩)
  · intro n b hb s hs' z hz
    rw [← hm n]
    exact le_trans (Finset.le_sup (f := e s.2) hz) (le_trans
      (Finset.le_sup (f := fun j : Step L => (labels (path δ b)).sup (e j.2))
        (List.mem_toFinset.mpr hs'))
      (Finset.le_sup (f := fun b => (path δ b).toFinset.sup
        fun j => (labels (path δ b)).sup (e j.2)) hb))

end Stationary

def CheckpointStationary : Prop :=
  ∃ (I L : Type u) (iord : LinearOrder I) (lord : LinearOrder L) (o : I) (base : L)
    (e : L → L → ℕ) (path : I → I → List (Step L)),
    #I = aleph 2 ∧ #L = aleph 1 ∧ (∀ i, o ≤ i) ∧ Initial I ∧ Numbering e ∧
      Nonempty (StableWalk path)

theorem walks_of_stationary (hs : CheckpointStationary.{u}) : CheckpointWalks.{u} := by
  obtain ⟨I, L, oi, ol, o, base, e, path, hi, hl, ho, hor, hn, ⟨W⟩⟩ := hs
  have hL : ℵ₀ < #L := by rw [hl]; exact aleph0_lt_aleph_one
  exact ⟨I, L, oi, ol, o, base, e, path, hi, hl, ho, hor, hn, W.good hL e⟩

theorem not_main_of_checkpoints (hs : CheckpointStationary.{u}) (hb : CheckpointBlocks.{u}) :
    ¬ (type_of% @OMA.S_mo_114688.main.{u}) :=
  not_main_from_walks (walks_of_stationary hs) hb

namespace Ladder

section Codes

variable {X : Type u} {Y : Type*} [LinearOrder X]

/-- At each point give distinct indices to the points strictly below it. -/
def CodesBelow (p : X → X → Y) : Prop :=
  ∀ b, Set.InjOn (p b) (Set.Iio b)

variable [LinearOrder Y]

/-- For a walk to a, choose the lowest index among entries at least a.
The entries need not have been enumerated in increasing order. -/
structure Scan (X : Type u) (Y : Type*) [LinearOrder X] [LinearOrder Y] where
  idx : X → X → Y
  inj : CodesBelow idx
  hop : X → X → X
  ge : ∀ b a, a < b → a ≤ hop b a
  lt : ∀ b a, a < b → hop b a < b
  best : ∀ b a, a < b → ∀ y, a ≤ y → y < b → idx b (hop b a) ≤ idx b y

theorem makeScan [WellFoundedLT Y] (p : X → X → Y) (hp : CodesBelow p) :
    Nonempty (Scan X Y) := by
  classical
  have pick (b a : X) : ∃ x, a < b →
      a ≤ x ∧ x < b ∧ ∀ y, a ≤ y → y < b → p b x ≤ p b y := by
    by_cases h : a < b
    · let S := p b '' Set.Ico a b
      have hn : S.Nonempty := ⟨_, a, ⟨le_rfl, h⟩, rfl⟩
      obtain ⟨x, hx, he⟩ := wellFounded_lt.min_mem S hn
      refine ⟨x, fun _ => ⟨hx.1, hx.2, ?_⟩⟩
      intro y hay hyb
      rw [he]
      exact wellFounded_lt.min_le (show p b y ∈ S from ⟨y, ⟨hay, hyb⟩, rfl⟩)
    exact ⟨a, fun ha => (h ha).elim⟩
  choose g hg using pick
  exact ⟨⟨p, hp, g, fun b a h => (hg b a h).1, fun b a h => (hg b a h).2.1,
    fun b a h => (hg b a h).2.2⟩⟩

end Codes

section Numberings

variable {L : Type u} [LinearOrder L] [WellFoundedLT L] (s : Scan L ℕ)

def enumVal : L → L → ℕ :=
  wellFounded_lt.fix (C := fun _ : L => L → ℕ) (fun b prev a =>
    if h : a < b then max (s.idx b (s.hop b a)) (prev (s.hop b a) (s.lt b a h) a)
    else 0)

lemma enum_lt {b a : L} (h : a < b) :
    enumVal s b a = max (s.idx b (s.hop b a)) (enumVal s (s.hop b a) a) := by
  unfold enumVal
  rw [WellFounded.fix_eq]
  simp only [dif_pos h]

lemma enum_ge {b a : L} (h : b ≤ a) : enumVal s b a = 0 := by
  unfold enumVal
  rw [WellFounded.fix_eq]
  simp only [dif_neg (not_lt.mpr h)]

def small (b : L) (k : ℕ) := {a | a < b ∧ enumVal s b a ≤ k}
def cuts (b : L) (k : ℕ) := {a | a < b ∧ s.idx b a ≤ k}
def diff (i j : L) := {a | a < i ∧ a < j ∧ enumVal s i a ≠ enumVal s j a}

lemma cuts_fin (b : L) (k : ℕ) : (cuts s b k).Finite := by
  have h : (s.idx b '' cuts s b k).Finite := by
    apply (Set.finite_Iic k).subset
    rintro _ ⟨a, ha, rfl⟩
    exact ha.2
  exact h.of_finite_image ((s.inj b).mono (fun _ ha => ha.1))

lemma small_fin (b : L) (k : ℕ) : (small s b k).Finite := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    have hf : (⋃ y ∈ cuts s b k, insert y (small s y k)).Finite :=
      (cuts_fin s b k).biUnion (fun y hy => (ih y hy.1).insert y)
    apply hf.subset
    rintro a ⟨ha, hk⟩
    rw [enum_lt s ha, max_le_iff] at hk
    refine Set.mem_iUnion.mpr ⟨s.hop b a, Set.mem_iUnion.mpr
      ⟨⟨s.lt b a ha, hk.1⟩, ?_⟩⟩
    rcases (s.ge b a ha).eq_or_lt with he | hl
    · exact Or.inl he
    exact Or.inr ⟨hl, hk.2⟩

lemma diff_flip {i j : L} (h : (diff s i j).Finite) : (diff s j i).Finite := by
  exact h.subset (fun _ ha => ⟨ha.2.1, ha.1, Ne.symm ha.2.2⟩)

lemma diff_lt (j : L) : ∀ i < j, (diff s i j).Finite := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro i hi
    have pair (y : L) (hy : y < j) : (diff s i y).Finite := by
      rcases lt_trichotomy i y with h | rfl | h
      · exact ih y hy i h
      · exact Set.finite_empty.subset (fun _ ha => (ha.2.2 rfl).elim)
      · exact diff_flip s (ih i hi y h)
    let k := s.idx j i
    have hf : (⋃ y ∈ cuts s j k, insert y (small s y k ∪ diff s i y)).Finite :=
      (cuts_fin s j k).biUnion (fun y hy =>
        ((small_fin s y k).union (pair y hy.1)).insert y)
    apply hf.subset
    rintro a ⟨hai, haj, hd⟩
    have hk : s.idx j (s.hop j a) ≤ k := s.best j a haj i hai.le hi
    refine Set.mem_iUnion.mpr ⟨s.hop j a, Set.mem_iUnion.mpr
      ⟨⟨s.lt j a haj, hk⟩, ?_⟩⟩
    rcases (s.ge j a haj).eq_or_lt with he | hl
    · exact Or.inl he
    right
    rcases le_or_gt (enumVal s (s.hop j a) a) k with h | h
    · exact Or.inl ⟨hl, h⟩
    rw [enum_lt s haj, max_eq_right (hk.trans h.le)] at hd
    exact Or.inr ⟨hai, hl, hd⟩

theorem coherent : Numbering (enumVal s) := by
  refine ⟨small_fin s, ?_⟩
  intro i j
  have hf : (diff s i j).Finite := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact diff_lt s j i h
    · exact Set.finite_empty.subset (fun _ ha => (ha.2.2 rfl).elim)
    · exact diff_flip s (diff_lt s i j h)
  exact hf.subset (fun _ ha => ⟨ha.1, lt_of_not_ge (fun h => ha.2.2 (enum_ge s h)),
    Ne.symm ha.2.1⟩)

end Numberings

section Bounds

variable {X : Type*} {Y : Type*} [LinearOrder X]

def Tall (X Y : Type*) [LinearOrder X] : Prop :=
  ∀ f : Y → X, ∃ b, ∀ y, f y < b

def Indices (p : X → X → Y) : Prop := ∀ b, Set.InjOn (p b) (Set.Iic b)

lemma Indices.below {p : X → X → Y} (h : Indices p) : CodesBelow p :=
  fun b => (h b).mono (fun _ ha => le_of_lt ha)

lemma Tall.higher [Nonempty X] [Nonempty Y] (h : Tall X Y) (x : X) :
    ∃ b, x < b := by
  obtain ⟨b, hb⟩ := h (fun _ => x)
  exact ⟨b, hb (Classical.choice (inferInstance : Nonempty Y))⟩

lemma Tall.onSet {D : Type*} (h : Tall X Y) (S : Set D) (p : D → Y)
    (hp : Set.InjOn p S) (g : D → X) (x : X) :
    ∃ b, ∀ d ∈ S, g d < b := by
  classical
  let f (y : Y) := if e : ∃ d ∈ S, p d = y then g e.choose else x
  obtain ⟨b, hb⟩ := h f
  refine ⟨b, fun d hd => ?_⟩
  have e : ∃ d' ∈ S, p d' = p d := ⟨d, hd, rfl⟩
  have he := hp e.choose_spec.1 hd e.choose_spec.2
  simpa only [f, dif_pos e, he] using hb (p d)

lemma Tall.below (h : Tall X Y) {p : X → X → Y} (hp : Indices p) (g : X → X)
    (x : X) : ∃ b, ∀ y ≤ x, g y < b :=
  h.onSet (Set.Iic x) (p x) (hp x) g x

end Bounds

section Indices

variable {X : Type*} {Y : Type*} [LinearOrder X]

lemma indices_of_strict [Nontrivial Y] (pair : Y × Y ↪ Y)
    (h : ∀ b : X, Nonempty (Set.Iio b ↪ Y)) : ∃ p : X → X → Y, Indices p := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne Y
  let f := fun b => Classical.choice (h b)
  let p (b a : X) := pair (if h : a < b then (u, f b ⟨a, h⟩) else (v, v))
  refine ⟨p, ?_⟩
  intro b a ha a' ha' he
  have he' := pair.injective he
  change a ≤ b at ha
  change a' ≤ b at ha'
  rcases ha.eq_or_lt with rfl | h1 <;> rcases ha'.eq_or_lt with rfl | h2
  · rfl
  · simp [h2, Ne.symm huv] at he'
  · simp [h1, huv] at he'
  · simp only [dif_pos h1, dif_pos h2, Prod.mk.injEq] at he'
    exact congrArg Subtype.val ((f b).injective he'.2)

lemma tall_of_indices {p : X → X → Y} (hp : Indices p)
    (h : ∀ g : X → Y × Y, Function.Injective g → False) : Tall X Y := by
  intro f
  by_contra! hn
  choose t ht using hn
  apply h (fun a => (t a, p (f (t a)) a))
  intro a b he
  have he' : t a = t b ∧ p (f (t a)) a = p (f (t b)) b := Prod.mk.inj he
  have ha := ht a
  rw [he'.1] at ha
  exact hp (f (t b)) ha (ht b) (by rw [← he'.2, he'.1])

end Indices

section Stationarity

variable {I L : Type u} [LinearOrder I] [LinearOrder L]

/-- Points where all countable subsets strictly below have a bound strictly below. -/
def Wide (δ : I) : Prop :=
  (∃ x, x < δ) ∧ ∀ f : ℕ → I, (∀ n, f n < δ) → ∃ c < δ, ∀ n, f n ≤ c

/-- Meeting the closure sets used here suffices. -/
def Meets (A : Set I) : Prop :=
  ∀ (i : I) (f : I → I), ∃ δ ∈ A, i < δ ∧ ∀ x < δ, f x < δ

variable [Nonempty L] [WellFoundedLT L] [WellFoundedLT I]

lemma chain (hi : Tall I L) (i : I) (F : I → I) :
    ∃ g : L → I, (∀ t, i < g t) ∧ ∀ s t, s < t → F (g s) < g t := by
  classical
  let advance (t : L) (prev : ∀ s : L, s < t → I) :=
    (hi (fun s => if h : s < t then F (prev s h) else i)).choose
  let g : L → I := wellFounded_lt.fix (C := fun _ : L => I) advance
  have hg (t s : L) : (if s < t then F (g s) else i) < g t := by
    have he : g t = advance t (fun s _ => g s) := by
      unfold g
      rw [WellFounded.fix_eq]
    rw [he]
    have h := (hi (fun s => if _h : s < t then F (g s) else i)).choose_spec s
    simpa only [advance, dite_eq_ite] using h
  refine ⟨g, fun t => ?_, fun s t h => ?_⟩
  · simpa only [if_neg (lt_irrefl t)] using hg t t
  · simpa only [if_pos h] using hg t s

lemma wide_meets (hi : Tall I L) (hl : Tall L ℕ)
    {p : I → I → L} (hp : Indices p) : Meets {δ : I | Wide δ} := by
  classical
  intro i f
  choose F hF using fun x => hi.below hp (fun y => max y (f y)) x
  obtain ⟨g, hg, hg'⟩ := chain hi i F
  have hmono : StrictMono g := fun s t h =>
    ((le_max_left _ _).trans_lt (hF (g s) (g s) le_rfl)).trans (hg' s t h)
  let B := {b | ∀ t, g t ≤ b}
  have hn : B.Nonempty := by
    obtain ⟨b, hb⟩ := hi g
    exact ⟨b, fun t => (hb t).le⟩
  let δ := wellFounded_lt.min B hn
  have hu : ∀ t, g t ≤ δ := wellFounded_lt.min_mem B hn
  have gt (t : L) : g t < δ := by
    obtain ⟨s, hs⟩ := hl.higher t
    exact (hmono hs).trans_le (hu s)
  have co (x : I) (hx : x < δ) : ∃ t, x < g t := by
    by_contra! h
    exact wellFounded_lt.not_lt_min B (show x ∈ B from h) hx
  have hid := (hg (Classical.choice (inferInstance : Nonempty L))).trans (gt _)
  refine ⟨δ, ⟨⟨i, hid⟩, ?_⟩, hid, ?_⟩
  · intro a ha
    choose t ht using fun n => co (a n) (ha n)
    obtain ⟨s, hs⟩ := hl t
    exact ⟨g s, gt s, fun n => ((ht n).trans (hmono (hs n))).le⟩
  · intro x hx
    obtain ⟨s, hs⟩ := co x hx
    obtain ⟨t, ht⟩ := hl.higher s
    exact ((le_max_right _ _).trans_lt (hF (g s) x hs.le)).trans
      ((hg' s t ht).trans (gt t))

lemma meets_press {A : Set I} (h : Meets A) (f : I → I) (hf : ∀ x ∈ A, f x < x)
    (i₀ : I) : ∃ c, ∀ i, ∃ x ∈ A, i < x ∧ f x = c := by
  by_contra hn
  have h' (c : I) : ∃ i, ∀ x ∈ A, f x = c → x ≤ i := by
    by_contra! hbad
    apply hn
    refine ⟨c, fun i => ?_⟩
    obtain ⟨x, hx, he, hi⟩ := hbad i
    exact ⟨x, hx, hi, he⟩
  choose g hg using h'
  obtain ⟨δ, hδ, _, hcl⟩ := h i₀ g
  exact (hcl _ (hf δ hδ)).not_ge (hg _ δ hδ rfl)

lemma split_one (hi : Tall I L) (p : I → I → L) (h : Meets {δ : I | Wide δ}) (ξ : I) :
    ∃ z, Meets {δ : I | Wide δ ∧ ξ < δ ∧ p δ ξ = z} := by
  by_contra! hn
  have bad (z : L) : ∃ i : I, ∃ f : I → I,
      ¬ ∃ δ ∈ {δ : I | Wide δ ∧ ξ < δ ∧ p δ ξ = z},
        i < δ ∧ ∀ x < δ, f x < δ := by
    obtain ⟨i, hi'⟩ := not_forall.mp (hn z)
    exact ⟨i, not_forall.mp hi'⟩
  choose i f hf using bad
  obtain ⟨b, hb⟩ := hi i
  choose F hF using fun x => hi (fun z => f z x)
  obtain ⟨δ, hw, hδ, hc⟩ := h (max ξ b) F
  exact hf (p δ ξ) ⟨δ, ⟨hw, (le_max_left _ _).trans_lt hδ, rfl⟩,
    (hb _).trans ((le_max_right _ _).trans_lt hδ),
    fun x hx => (hF x _).trans (hc x hx)⟩

lemma stationary_labels (hi : Tall I L) (hl : Tall L ℕ)
    {p : I → I → L} (hp : Indices p) (o : I) (base : L) :
    ∃ (S : L → Set I) (lab : I → L), (∀ t, Meets (S t)) ∧
      ∀ t, ∀ δ ∈ S t, Wide δ ∧ lab δ = t := by
  classical
  choose k hk using split_one hi p (wide_meets hi hl hp)
  have common : ∃ z, ∀ i, ∃ x, i < x ∧ k x = z := by
    by_contra hn
    have bnd (z : L) : ∃ i, ∀ x, k x = z → x ≤ i := by
      by_contra! h
      apply hn
      refine ⟨z, fun i => ?_⟩
      obtain ⟨x, he, hi'⟩ := h i
      exact ⟨x, hi', he⟩
    choose b hb using bnd
    obtain ⟨c, hc⟩ := hi b
    exact (hc (k c)).not_ge (hb _ c rfl)
  obtain ⟨z, hz⟩ := common
  choose F hF hzF using hz
  obtain ⟨g, _, hg⟩ := chain hi o F
  let a (t : L) := F (g t)
  have hai : StrictMono a := fun s t h => (hg s t h).trans (hF _)
  let S (t : L) := {δ : I | Wide δ ∧ a t < δ ∧ p δ (a t) = z}
  have hs (t : L) : Meets (S t) := by
    have he : k (a t) = z := hzF _
    simpa only [he] using hk (a t)
  let lab (δ : I) := if h : ∃ t, δ ∈ S t then h.choose else base
  refine ⟨S, lab, hs, fun t δ h => ⟨h.1, ?_⟩⟩
  have he : ∃ s, δ ∈ S s := ⟨t, h⟩
  have hc : δ ∈ S he.choose := he.choose_spec
  simp only [lab, dif_pos he]
  exact hai.injective (hp.below δ hc.2.1 h.2.1 (hc.2.2.trans h.2.2.symm))

end Stationarity

section Walk

variable {I L : Type u} [LinearOrder I] [LinearOrder L]

lemma simultaneous {δ : I} (hw : Wide δ) {D : Type*} (T : Finset D) (P : D → I → Prop)
    (h : ∀ b ∈ T, ∃ c < δ, ∀ a, c < a → a < δ → P b a) :
    ∃ c < δ, ∀ a, c < a → a < δ → ∀ b ∈ T, P b a := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨o, ho⟩ := hw.1
    exact ⟨o, ho, by simp⟩
  | @insert b T _ ih =>
    obtain ⟨c, hc, hc'⟩ := h b (Finset.mem_insert_self _ _)
    obtain ⟨d, hd, hd'⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    refine ⟨max c d, max_lt hc hd, ?_⟩
    intro a ha ha' y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hc' a ((le_max_left _ _).trans_lt ha) ha'
    exact hd' a ((le_max_right _ _).trans_lt ha) ha' y hy'

variable (s : Scan I L)

lemma low_indices {p : L → L → ℕ} (hp : Indices p)
    {δ : I} (hw : Wide δ) (b : I) (hb : δ ≤ b) (z : L) :
    ∃ c < δ, ∀ y < δ, s.idx b y ≤ z → y ≤ c := by
  classical
  obtain ⟨o, ho⟩ := hw.1
  let P (n : ℕ) (y : I) := y < δ ∧ s.idx b y ≤ z ∧ p z (s.idx b y) = n
  let g (n : ℕ) := if h : ∃ y, P n y then h.choose else o
  have hg (n : ℕ) : g n < δ := by
    dsimp only [g]
    split
    · rename_i h
      exact h.choose_spec.1
    · exact ho
  obtain ⟨c, hc, hc'⟩ := hw.2 g hg
  refine ⟨c, hc, ?_⟩
  intro y hy hz
  let n := p z (s.idx b y)
  have e : ∃ x, P n x := ⟨y, hy, hz, rfl⟩
  have he : e.choose = y :=
    s.inj b (e.choose_spec.1.trans_le hb) (hy.trans_le hb)
      (hp z e.choose_spec.2.1 hz e.choose_spec.2.2)
  simpa only [g, dif_pos e, he] using hc' n

def edge (b a : I) : L := s.idx b (s.hop b a)

lemma edge_large {p : L → L → ℕ} (hp : Indices p)
    {δ : I} (hw : Wide δ) (Z : Finset L) :
    ∃ c < δ, ∀ a, c < a → a < δ → ∀ z ∈ Z, z < edge s δ a := by
  apply simultaneous hw Z (fun z a => z < edge s δ a)
  intro z _
  obtain ⟨c, hc, h⟩ := low_indices s hp hw δ le_rfl z
  exact ⟨c, hc, fun a ha ha' => lt_of_not_ge fun he =>
    ha.not_ge ((s.ge δ a ha').trans (h _ (s.lt δ a ha') he))⟩

lemma hop_fixed {p : L → L → ℕ} (hp : Indices p) {δ b : I} (hw : Wide δ) (hb : δ < b) :
    ∃ c < δ, ∀ a, c < a → a < δ → s.hop b a = s.hop b δ := by
  obtain ⟨c, hc, h⟩ := low_indices s hp hw b hb.le (edge s b δ)
  refine ⟨c, hc, ?_⟩
  intro a ha ha'
  have hab := ha'.trans hb
  have hmin := s.best b a hab _ (ha'.le.trans (s.ge b δ hb)) (s.lt b δ hb)
  have hge : δ ≤ s.hop b a := by
    by_contra! hlt
    exact ha.not_ge ((s.ge b a hab).trans (h _ hlt hmin))
  exact s.inj b (s.lt b a hab) (s.lt b δ hb)
    (le_antisymm hmin (s.best b δ hb _ hge (s.lt b a hab)))

variable [WellFoundedLT I] (lab : I → L)

def route (a : I) : I → List (Step L) :=
  wellFounded_lt.fix (C := fun _ : I => List (Step L)) (fun b prev =>
    if h : a < b then (lab b, edge s b a) :: prev (s.hop b a) (s.lt b a h)
    else [])

lemma route_eq {a b : I} (h : a < b) :
    route s lab a b = (lab b, edge s b a) :: route s lab a (s.hop b a) := by
  unfold route
  rw [WellFounded.fix_eq]
  simp only [dif_pos h]

lemma route_self (a : I) : route s lab a a = [] := by
  unfold route
  rw [WellFounded.fix_eq]
  simp only [dif_neg (lt_irrefl a)]

lemma route_stable {p : L → L → ℕ} (hp : Indices p) {δ : I} (hw : Wide δ)
    (b : I) : δ ≤ b → ∃ c < δ, ∀ a, c < a → a < δ →
      route s lab a b = route s lab δ b ++ route s lab a δ := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro h
    rcases h.eq_or_lt with rfl | hb
    · obtain ⟨o, ho⟩ := hw.1
      exact ⟨o, ho, by simp only [route_self, List.nil_append, implies_true]⟩
    obtain ⟨c, hc, hfix⟩ := hop_fixed s hp hw hb
    obtain ⟨d, hd, hs⟩ := ih _ (s.lt b δ hb) (s.ge b δ hb)
    refine ⟨max c d, max_lt hc hd, ?_⟩
    intro a ha ha'
    have he := hfix a ((le_max_left _ _).trans_lt ha) ha'
    rw [route_eq s lab (ha'.trans hb), route_eq s lab hb, edge, he,
      hs a ((le_max_right _ _).trans_lt ha) ha']
    rfl

end Walk

section Assembly

variable {I L : Type u} [LinearOrder I] [LinearOrder L]

lemma block_above {p : I → I → L} (hp : Indices p) (hlt : #L < #I)
    (A : Set (Finset I)) (h : Blocks A) (x : I) :
    ∃ D ∈ A, ∀ b ∈ D, x < b := by
  classical
  by_contra! hn
  choose a ha hx using fun B : A => hn B.val B.property
  have hin : Function.Injective (fun B : A => p x (a B)) := by
    intro B C he
    have he' : a B = a C := hp x (hx B) (hx C) he
    apply Subtype.ext
    by_contra hne
    have hd := h.2.2 _ B.property _ C.property hne
    exact Finset.disjoint_left.mp hd (ha B) (by rw [he']; exact ha C)
  exact hlt.not_ge (h.1.trans (mk_le_of_injective hin))

lemma block_closed {p : I → I → L} (hp : Indices p) (hlt : #L < #I)
    {T : Set I} (hm : Meets T) (A : Set (Finset I)) (h : Blocks A) (i : I) :
    ∃ δ ∈ T, i < δ ∧ ∀ y < δ, ∃ D ∈ A, ∀ a ∈ D, y < a ∧ a < δ := by
  choose D hD hx using block_above hp hlt A h
  obtain ⟨δ, ht, hi, hc⟩ := hm i (fun y => (D y).max' (h.2.1 _ (hD y)))
  exact ⟨δ, ht, hi, fun y hy => ⟨D y, hD y, fun a ha =>
    ⟨hx y a ha, (Finset.le_max' _ _ ha).trans_lt (hc y hy)⟩⟩⟩

variable [WellFoundedLT I] [WellFoundedLT L] [Nonempty L]

lemma walk_exists (hi : Tall I L) (hl : Tall L ℕ)
    {p : I → I → L} {q : L → L → ℕ} (hp : Indices p) (hq : Indices q)
    (hlt : #L < #I) (o : I) (base : L) :
    ∃ path : I → I → List (Step L), Nonempty (StableWalk path) := by
  obtain ⟨s⟩ := makeScan p hp.below
  obtain ⟨S, lab, hm, hs⟩ := stationary_labels hi hl hp o base
  refine ⟨route s lab, ⟨{
    S := S
    bound := ?_
    press := fun t f hf => meets_press (hm t) f hf o
    above := block_above hp hlt
    closure := fun A h r => block_closed hp hlt (hm r) A h
    cf := fun r δ h => (hs r δ h).1.2
    first := edge s
    tail := fun b a => route s lab a (s.hop b a)
    lead := ?_
    large := fun r δ h => edge_large s hq (hs r δ h).1
    stable := ?_
  }⟩⟩
  · intro f
    obtain ⟨b, hb⟩ := hi f
    exact ⟨b, fun t => (hb t).le⟩
  · intro r δ h a ha
    rw [route_eq s lab ha, (hs r δ h).2]
  · intro r δ h D hD
    exact simultaneous (hs r δ h).1 D
      (fun b a => route s lab a b = route s lab δ b ++ route s lab a δ)
      (fun b hb => route_stable s lab hq (hs r δ h).1 b (hD b hb).le)

end Assembly

section Orders

lemma initial_exists (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) :
    ∃ (X : Type u) (ord : LinearOrder X) (o : X),
      #X = κ ∧ Initial X ∧ ∀ x, o ≤ x := by
  let X := κ.ord.ToType
  have hc : #X = κ := by
    exact (Cardinal.mk_toType κ.ord).trans (Cardinal.card_ord κ)
  haveI : Infinite X := Cardinal.infinite_iff.mpr (hk.trans hc.ge)
  have hn : (Set.univ : Set X).Nonempty := Set.univ_nonempty
  refine ⟨X, inferInstance, wellFounded_lt.min Set.univ hn, hc,
    ⟨inferInstance, ?_⟩, ?_⟩
  · intro x
    rw [hc]
    have h := Cardinal.lt_ord.mp (Ordinal.typein_lt_self (o := κ.ord) x)
    rw [Ordinal.card_typein] at h
    exact h
  · exact fun x => wellFounded_lt.min_le (Set.mem_univ x)

lemma large_order {I L : Type u} [LinearOrder I] (ini : Initial I)
    (hi : #I = aleph 2) (hl : #L = aleph 1) :
    ∃ p : I → I → L, Indices p ∧ Tall I L := by
  have hL : ℵ₀ ≤ #L := by rw [hl]; exact aleph0_le_aleph _
  haveI : Infinite L := Cardinal.infinite_iff.mpr hL
  have hlt : #L < #I := by rw [hl, hi]; exact aleph_lt_aleph.mpr (by norm_num)
  have smallI (b : I) : #(Set.Iio b) ≤ #L := by
    have hh := ini.2 b
    rw [hi, show (2 : Ordinal.{u}) = Order.succ 1 by
      rw [Order.succ_eq_add_one, one_add_one_eq_two], aleph_succ] at hh
    rw [hl]
    exact Order.lt_succ_iff.mp hh
  have hpair : #(L × L) ≤ #L := prod_bound hL le_rfl le_rfl
  obtain ⟨pair⟩ : Nonempty (L × L ↪ L) := hpair
  obtain ⟨p, hp⟩ := indices_of_strict (X := I) pair (fun b => smallI b)
  exact ⟨p, hp, tall_of_indices hp (fun _ h =>
    hlt.not_ge ((mk_le_of_injective h).trans (prod_bound hL le_rfl le_rfl)))⟩

lemma small_order {L : Type u} [LinearOrder L] (ini : Initial L)
    (hl : #L = aleph 1) : ∃ q : L → L → ℕ, Indices q ∧ Tall L ℕ := by
  have hlt : ℵ₀ < #L := by rw [hl]; exact aleph0_lt_aleph_one
  have count (b : L) : Nonempty (Set.Iio b ↪ ℕ) := by
    have hh := ini.2 b
    rw [hl, show (1 : Ordinal.{u}) = Order.succ 0 by
      rw [Order.succ_eq_add_one, zero_add], aleph_succ, aleph_zero] at hh
    haveI : Countable (Set.Iio b) := Cardinal.mk_le_aleph0_iff.mp (Order.lt_succ_iff.mp hh)
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Set.Iio b)
    exact ⟨⟨f, hf⟩⟩
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ℕ × ℕ)
  obtain ⟨q, hq⟩ := indices_of_strict (show ℕ × ℕ ↪ ℕ from ⟨f, hf⟩) count
  refine ⟨q, hq, tall_of_indices hq ?_⟩
  intro g hg
  let lift : L → ULift.{u} ℕ := fun x => ⟨f (g x)⟩
  have hi : Function.Injective lift :=
    fun _ _ h => hg (hf (congrArg ULift.down h))
  exact hlt.not_ge ((mk_le_of_injective hi).trans mk_le_aleph0)

end Orders

theorem stationary : CheckpointStationary.{u} := by
  obtain ⟨I, oi, o, hi, ini, ho⟩ := initial_exists.{u} (aleph 2) (aleph0_le_aleph _)
  obtain ⟨L, ol, base, hl, inl', _⟩ := initial_exists.{u} (aleph 1) (aleph0_le_aleph _)
  letI : WellFoundedLT I := ini.1
  letI : WellFoundedLT L := inl'.1
  letI : Nonempty L := ⟨base⟩
  obtain ⟨p, hp, ht⟩ := large_order ini hi hl
  obtain ⟨q, hq, ht'⟩ := small_order inl' hl
  obtain ⟨s⟩ := makeScan q hq.below
  have hlt : #L < #I := by rw [hl, hi]; exact aleph_lt_aleph.mpr (by norm_num)
  obtain ⟨path, hpath⟩ := walk_exists ht ht' hp hq hlt o base
  exact ⟨I, L, oi, ol, o, base, enumVal s, path, hi, hl, ho, ini, coherent s, hpath⟩

end Ladder

theorem checkpoint_stationary : CheckpointStationary.{u} := Ladder.stationary

theorem not_main_of_blocks (hb : CheckpointBlocks.{u}) :
    ¬ (type_of% @OMA.S_mo_114688.main.{u}) :=
  not_main_of_checkpoints checkpoint_stationary hb


/- Section 7.1. Large means larger than aleph one.
A maximal frequent root lets us pair vectors directly, without
first imposing a total ordering on the resulting blocks. -/
namespace Petals

universe w

variable {I L T U : Type u}

def Big (Y : Set T) : Prop := aleph 1 < #Y

variable [LinearOrder I]
def OnBlock (R P : Finset I) (a : Gamma I) : Prop :=
  a.support ⊆ R ∪ P ∧ (a.support.filter (· ∈ P)).Nonempty

def keys : Code L → Finset L
  | none => ∅
  | some (D, _, _) => D

/- Use a single finite set of coordinates both to separate positions
and to cover every code read in the background on R and P. -/
def Covers (ρ : I → Set L) (c : I → I → Code L) (R P : Finset I) (D : Finset L) : Prop :=
  Set.InjOn (tag ρ D) ↑(R ∪ P) ∧ ∀ x ∈ R ∪ P, ∀ y ∈ P, keys (c x y) ⊆ D

def Active (P : Finset I) (a : Gamma I) := a.support.filter (· ∈ P)

abbrev Word (L : Type u) := List (Finset L × ℤ)

def piece (ρ : I → Set L) (D : Finset L) (A : Finset I) (f : I → ℤ) : Word L :=
  (A.sort (· ≤ ·)).map (fun x => (tag ρ D x, f x))

def pet (ρ : I → Set L) (D : Finset L) (P : Finset I) (a : Gamma I) : Word L :=
  piece ρ D (Active P a) a

def tip (o : I) (P : Finset I) (a : Gamma I) : I :=
  if h : (Active P a).Nonempty then (Active P a).max' h else o

def Row (X : Set (Vec (Gamma I))) (R P : Finset I) {n : ℕ}
    (pt : Fin n → Gamma I) (μ : Fin n → K) : Prop :=
  Nonempty (Fin n) ∧ Function.Injective pt ∧ (∀ i, μ i ≠ 0) ∧
    (∀ i, OnBlock R P (pt i)) ∧
    ∃ v ∈ X, ∃ w ∈ X, v - w = ∑ i, Finsupp.single (pt i) (μ i)

structure Pattern (ρ : I → Set L) (c : I → I → Code L) (o : I)
    (X : Set (Vec (Gamma I))) where
  R : Finset I
  ho : o ∈ R
  Y : Set (Finset I)
  big : Big Y
  apart : Y.PairwiseDisjoint id
  ne : ∀ P ∈ Y, P.Nonempty
  bef : ∀ P ∈ Y, Before R P
  D : Finset L
  cov : ∀ P ∈ Y, Covers ρ c R P D
  n : ℕ
  pt : Finset I → Fin n → Gamma I
  μ : Fin n → K
  row : ∀ P ∈ Y, Row X R P (pt P) μ
  a : Fin n → R → ℤ
  b : Fin n → Word L
  s : Fin n → ℤ
  sign : ∀ P ∈ Y, ∀ i, signAt (-(pt P i)) (tip o P (pt P i)) = s i
  root : ∀ P ∈ Y, ∀ i, ∀ x : R, pt P i x.val = a i x
  leaf : ∀ P ∈ Y, ∀ i, pet ρ D P (pt P i) = b i

end Petals

def CheckpointPatterns : Prop :=
  ∀ (I L : Type u) [LinearOrder I] (o : I) (ρ : I → Set L) (c : I → I → Code L),
    #I = aleph 2 → #L = aleph 1 → Initial I → Function.Injective ρ →
    ∀ X : Set (Vec (Gamma I)), #I ≤ #X → Nonempty (Petals.Pattern ρ c o X)

def CheckpointRealization : Prop :=
  ∀ (I L : Type u) [LinearOrder I] (o : I) (ρ : I → Set L) (c : I → I → Code L),
    #I = aleph 2 → ∀ X : Set (Vec (Gamma I)), Petals.Pattern ρ c o X →
      ∃ B : Frame ρ c (Finsupp.single o 1) X, B.matched

theorem blocks_of_patterns (hp : CheckpointPatterns.{u}) (hr : CheckpointRealization.{u}) :
    CheckpointBlocks.{u} := by
  intro I L ord o ρ c hi hl _ hor hρ X hx
  obtain ⟨B⟩ := hp I L o ρ c hi hl hor hρ X hx
  exact hr I L o ρ c hi X B

theorem not_main_of_patterns (hs : CheckpointStationary.{u}) (hp : CheckpointPatterns.{u})
    (hr : CheckpointRealization.{u}) : ¬ (type_of% @OMA.S_mo_114688.main.{u}) :=
  not_main_from_walks (walks_of_stationary hs) (blocks_of_patterns hp hr)

namespace Petals

universe v₁

variable {I L T U : Type u}

lemma big_iff {Y : Set T} : Big Y ↔ aleph 2 ≤ #Y := by
  simp only [Big, show (2 : Ordinal.{u}) = Order.succ 1 by
    rw [Order.succ_eq_add_one, one_add_one_eq_two], aleph_succ, Order.succ_le_iff]

lemma mk_le_of_subset {S V : Set T} (h : S ⊆ V) : #S ≤ #V :=
  mk_le_of_injective (f := fun x : S => (⟨x.val, h x.property⟩ : V))
    (fun _ _ e => Subtype.ext (congrArg (fun z : V => z.val) e))

lemma small_cover (Y : Set T) (A : Set U) (F : U → Set T)
    (ha : #A ≤ aleph 1) (hf : ∀ a ∈ A, #(F a) ≤ aleph 1)
    (hc : ∀ t ∈ Y, ∃ a ∈ A, t ∈ F a) : #Y ≤ aleph 1 := by
  classical
  have sub : Y ⊆ ⋃ a ∈ A, F a := by
    intro t ht
    obtain ⟨a,ha,hm⟩ := hc t ht
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha,hm⟩⟩
  apply (mk_le_of_subset sub).trans
  apply (mk_biUnion_le F A).trans
  have hbound : (⨆ a : A, #(F a.val)) ≤ aleph 1 := ciSup_le' (fun a => hf a.val a.property)
  exact (mul_le_mul' ha hbound).trans (Cardinal.mul_eq_self (aleph0_le_aleph _)).le

lemma thin {Y : Set T} (hy : Big Y) (f : T → U) (hu : #U ≤ aleph 1) :
    ∃ (Z : Set T) (a : U), Big Z ∧ Z ⊆ Y ∧ ∀ t ∈ Z, f t = a := by
  classical
  let F := fun a => {t ∈ Y | f t = a}
  have h : ∃ a, Big (F a) := by
    by_contra! hn
    apply hy.not_ge
    apply small_cover Y Set.univ F (by simpa using hu)
    · exact fun a _ => le_of_not_gt (hn a)
    · exact fun t ht => ⟨f t, trivial, ht, rfl⟩
  obtain ⟨a, ha⟩ := h
  exact ⟨F a, a, ha, fun _ ht => ht.1, fun _ ht => ht.2⟩

lemma thin_count {Y : Set T} (hy : Big Y) {V : Type v₁} [Countable V] (f : T → V) :
    ∃ (Z : Set T) (a : V), Big Z ∧ Z ⊆ Y ∧ ∀ t ∈ Z, f t = a := by
  classical
  letI := Encodable.ofCountable V
  let g := fun t => ULift.up.{u} (Encodable.encode (α := V) (f t))
  obtain ⟨Z, a, hz, hs, he⟩ := thin hy g (mk_le_aleph0.trans (aleph0_le_aleph _))
  have hn : Z.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hz
    simp [Big] at hz
  obtain ⟨t, ht⟩ := hn
  refine ⟨Z, f t, hz, hs, fun s h => ?_⟩
  have hx := congrArg ULift.down ((he s h).trans (he t ht).symm)
  exact Encodable.encode_injective hx

lemma Big.two {Y : Set T} (hy : Big Y) : ∃ v ∈ Y, ∃ w ∈ Y, v ≠ w := by
  by_contra! h
  haveI : Subsingleton Y := ⟨fun v w => Subtype.ext (h v v.property w w.property)⟩
  exact hy.not_ge (mk_le_aleph0.trans (aleph0_le_aleph _))

lemma Big.remove {Y Z : Set T} (hy : Big Y) (hz : #Z ≤ aleph 1) : Big (Y \ Z) := by
  by_contra hn
  apply hy.not_ge
  have h : #(Y \ Z : Set T) ≤ aleph 1 := le_of_not_gt hn
  have hu : Y ⊆ (Y \ Z) ∪ Z := by intro t ht; by_cases a : t ∈ Z <;> simp [ht, a]
  exact (mk_le_of_subset hu).trans ((mk_union_le _ _).trans
    ((add_le_add h hz).trans (Cardinal.add_eq_self (aleph0_le_aleph _)).le))

set_option maxHeartbeats 900000 in
lemma big_root (Y : Set T) (hy : Big Y) (f : T → Finset I) (n : ℕ)
    (hn : ∀ t ∈ Y, (f t).card ≤ n) (o : I) (ho : ∀ t ∈ Y, o ∈ f t) :
    ∃ R : Finset I, o ∈ R ∧ Big {t ∈ Y | R ⊆ f t} ∧
      ∀ i ∉ R, #({t ∈ Y | R ⊆ f t ∧ i ∈ f t} : Set T) ≤ aleph 1 := by
  classical
  let p := fun k => ∃ R : Finset I, o ∈ R ∧ R.card = k ∧ Big {t ∈ Y | R ⊆ f t}
  have hp : p 1 := by
    refine ⟨{o}, by simp, by simp, ?_⟩
    exact (show aleph 1 < #Y from hy).trans_le
      (mk_le_of_subset (show Y ⊆ {t ∈ Y | ({o} : Finset I) ⊆ f t} from
        fun t ht => ⟨ht, Finset.singleton_subset_iff.mpr (ho t ht)⟩))
  have bound : ∀ k, p k → k ≤ n := by
    rintro k ⟨R, _, rfl, hr⟩
    obtain ⟨t, ht, _⟩ := hr.two
    exact (Finset.card_le_card ht.2).trans (hn t ht.1)
  let S := (Finset.range (n+1)).filter p
  have hs : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound 1 hp)), hp⟩⟩
  obtain ⟨R, ho', he, hr⟩ : p (S.max' hs) := (Finset.mem_filter.mp (S.max'_mem hs)).2
  refine ⟨R, ho', hr, fun i hi => ?_⟩
  by_contra! ht
  have hq : p (R.card+1) := by
    refine ⟨insert i R, Finset.mem_insert_of_mem ho', Finset.card_insert_of_notMem hi, ?_⟩
    apply ht.trans_le
    apply mk_le_of_subset
    intro t h
    exact ⟨h.1, Finset.insert_subset h.2.2 h.2.1⟩
  have hm : R.card+1 ≤ S.max' hs := Finset.le_max' S _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound _ hq)), hq⟩)
  omega

variable [LinearOrder I]

def foot (o : I) (v : Vec (Gamma I)) : Finset I :=
  insert o (v.support.biUnion fun a => a.support)

def Bud (X : Set (Vec (Gamma I))) (R P : Finset I) : Prop :=
  P.Nonempty ∧ Before R P ∧
    ∃ v ∈ X, ∃ w ∈ X, v ≠ w ∧ ∀ a ∈ (v-w).support, OnBlock R P a

abbrev RootPt (R : Finset I) := {a : Gamma I // a.support ⊆ R}

instance root_count (R : Finset I) : Countable (RootPt R) := by
  let f : RootPt R → R → ℤ := fun a i => a.val i
  apply Function.Injective.countable (f := f)
  intro a b he
  apply Subtype.ext
  ext i
  by_cases hi : i ∈ R
  · exact congrFun he ⟨i,hi⟩
  · have h₁ : a.val i = 0 := by
      by_contra h
      exact hi (a.property (Finsupp.mem_support_iff.mpr h))
    have h₂ : b.val i = 0 := by
      by_contra h
      exact hi (b.property (Finsupp.mem_support_iff.mpr h))
    exact h₁.trans h₂.symm

def restrictPt (R : Finset I) (a : Gamma I) : RootPt R :=
  if h : a.support ⊆ R then ⟨a,h⟩ else ⟨0,by simp⟩

def rootData (R : Finset I) (v : Vec (Gamma I)) : Finset (RootPt R × K) := by
  classical
  exact (v.support.filter fun a => a.support ⊆ R).image fun a => (restrictPt R a, v a)

lemma mem_rootData (R : Finset I) (v : Vec (Gamma I)) (a : RootPt R) (b : K) :
    (a,b) ∈ rootData R v ↔ v a.val ≠ 0 ∧ v a.val = b := by
  classical
  unfold rootData
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hx
    have eq : x = a.val := by
      have hval := congrArg (fun z : RootPt R × K => z.1.val) he
      simpa only [restrictPt, dif_pos hs] using hval
    rw [← eq]
    exact ⟨Finsupp.mem_support_iff.mp hm, (Prod.mk.inj he).2⟩
  · rintro ⟨h,rfl⟩
    exact Finset.mem_image.mpr ⟨a.val, Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr h,a.property⟩, by simp [restrictPt,a.property]⟩

lemma root_cancel {R : Finset I} {v w : Vec (Gamma I)} (he : rootData R v = rootData R w)
    (a : Gamma I) (ha : a ∈ (v-w).support) : ¬ a.support ⊆ R := by
  intro hr
  have h : v a ≠ w a := by simpa [Finsupp.mem_support_iff, sub_ne_zero] using ha
  let x : RootPt R := ⟨a, hr⟩
  by_cases hv : v a = 0
  · have hw : w a ≠ 0 := fun hz => h (hv.trans hz.symm)
    have hm := (mem_rootData R w x (w a)).mpr ⟨hw,rfl⟩
    rw [← he] at hm
    exact h ((mem_rootData R v x (w a)).mp hm).2
  · have hm := (mem_rootData R v x (v a)).mpr ⟨hv,rfl⟩
    rw [he] at hm
    exact h ((mem_rootData R w x (v a)).mp hm).2.symm

set_option maxHeartbeats 900000 in
lemma make_bud {o : I} {X : Set (Vec (Gamma I))} {R : Finset I} {S : Set I}
    (hs : ∀ i ∉ S, ∀ r ∈ R, r < i)
    {v w : Vec (Gamma I)} (hv : v ∈ X) (hw : w ∈ X) (hne : v ≠ w)
    (he : rootData R v = rootData R w)
    (h₁ : ∀ i ∈ foot o v, i ∉ R → i ∉ S)
    (h₂ : ∀ i ∈ foot o w, i ∉ R → i ∉ S) :
    ∃ P, Bud X R P ∧ ∀ i ∈ P, i ∉ S := by
  classical
  let P := (foot o v ∪ foot o w) \ R
  have hp : ∀ i ∈ P, i ∉ S := by
    intro i hi
    obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp hi).elim (fun h => h₁ i h hn) (fun h => h₂ i h hn)
  have hon : ∀ a ∈ (v-w).support, OnBlock R P a := by
    intro a ha
    have h : a.support ⊆ R ∪ P := by
      intro i hi
      by_cases hr : i ∈ R
      · exact Finset.mem_union_left _ hr
      refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hr⟩)
      rcases Finset.mem_union.mp (Finsupp.support_sub ha) with hm | hm
      · exact Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a,hm,hi⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a,hm,hi⟩))
    refine ⟨h, ?_⟩
    by_contra hn
    apply root_cancel he a ha
    intro i hi
    exact (Finset.mem_union.mp (h hi)).resolve_right
      (fun hm => hn ⟨i, Finset.mem_filter.mpr ⟨hi, hm⟩⟩)
  obtain ⟨a,ha⟩ : (v-w).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨i,hi⟩ := (hon a ha).2
  exact ⟨P, ⟨⟨i,(Finset.mem_filter.mp hi).2⟩,
    fun r hr j hj => hs j (hp j hj) r hr, v,hv,w,hw,hne,hon⟩, hp⟩

lemma small_join {A B : Set I} (ha : #A ≤ aleph 1) (hb : #B ≤ aleph 1) :
    #(A ∪ B : Set I) ≤ aleph 1 :=
  (mk_union_le _ _).trans ((add_le_add ha hb).trans
    (Cardinal.add_eq_self (aleph0_le_aleph _)).le)

lemma small_initial (hi : #I = aleph 2) (hor : Initial I) (R : Finset I) :
    #({x : I | ∃ r ∈ R, x ≤ r} : Set I) ≤ aleph 1 := by
  apply small_cover _ (↑R : Set I) (fun r => Set.Iic r)
    (mk_le_aleph0.trans (aleph0_le_aleph _)) _ (fun _ h => h)
  intro r hr
  have h := hor.2 r
  rw [hi, show (2 : Ordinal.{u}) = Order.succ 1 by
    rw [Order.succ_eq_add_one, one_add_one_eq_two], aleph_succ, Order.lt_succ_iff] at h
  have he : Set.Iic r = Set.Iio r ∪ {r} := by ext x; simp [le_iff_lt_or_eq]
  rw [he]
  have hsing : #({r} : Set I) ≤ aleph 1 :=
    mk_le_aleph0.trans (aleph0_le_aleph _)
  exact small_join (A := Set.Iio r) (B := {r}) h hsing

/- Avoid any prescribed small set outside R. The root-only part
of each vector is a countable choice. Equal root-only parts
cancel in the difference. -/
set_option maxHeartbeats 900000 in
lemma avoid (o : I) (hi : #I = aleph 2) (hor : Initial I)
    (X : Set (Vec (Gamma I))) (hx : Big X) :
    ∃ R : Finset I, o ∈ R ∧
      ∀ S : Set I, #S ≤ aleph 1 → ∃ P, Bud X R P ∧ ∀ i ∈ P, i ∉ S := by
  classical
  obtain ⟨Y,n,hy,hsub,he⟩ := thin_count hx (fun v => (foot o v).card)
  obtain ⟨R,ho,hr,hf⟩ := big_root Y hy (foot o) n (fun v hv => (he v hv).le) o
    (fun v _ => Finset.mem_insert_self _ _)
  refine ⟨R,ho,fun S hs => ?_⟩
  let A := S ∪ {x : I | ∃ r ∈ R, x ≤ r}
  have ha : #A ≤ aleph 1 := small_join hs (small_initial hi hor R)
  let Z := {v ∈ Y | R ⊆ foot o v ∧ ∃ i ∈ A \ ↑R, i ∈ foot o v}
  have hz : #Z ≤ aleph 1 := by
    refine small_cover Z (A \ ↑R) (fun i => {v ∈ Y | R ⊆ foot o v ∧ i ∈ foot o v})
      ((mk_le_of_subset Set.diff_subset).trans ha) (fun i hi => hf i hi.2) ?_
    rintro v ⟨hv, hv', i, hi, hm⟩
    exact ⟨i, hi, hv, hv', hm⟩
  obtain ⟨U, d, hu, hU, hd⟩ := thin_count (hr.remove hz) (rootData R)
  have good (v) (hv : v ∈ U) (i) (hm : i ∈ foot o v) (hn : i ∉ R) : i ∉ A :=
    fun h => (hU hv).2 ⟨(hU hv).1.1, (hU hv).1.2, i, ⟨h,hn⟩,hm⟩
  obtain ⟨v,hv,w,hw,hne⟩ := hu.two
  obtain ⟨P, hp, ha'⟩ := make_bud (S := A)
    (fun i hn r hm => lt_of_not_ge fun h => hn (.inr ⟨r,hm,h⟩))
    (hsub (hU hv).1.1) (hsub (hU hw).1.1) hne ((hd v hv).trans (hd w hw).symm)
    (good v hv) (good w hw)
  exact ⟨P,hp,fun i hm h => ha' i hm (.inl h)⟩

set_option maxHeartbeats 900000 in
lemma buds (o : I) (hi : #I = aleph 2) (hor : Initial I)
    (X : Set (Vec (Gamma I))) (hx : Big X) :
    ∃ (R : Finset I) (Y : Set (Finset I)), o ∈ R ∧ Big Y ∧
      (∀ P ∈ Y, Bud X R P) ∧ Y.PairwiseDisjoint id := by
  classical
  obtain ⟨R, ho, ha⟩ := avoid o hi hor X hx
  let F := {Y : Set (Finset I) | (∀ P ∈ Y, Bud X R P) ∧ Y.PairwiseDisjoint id}
  have hchain : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ ub ∈ F, ∀ s ∈ c, s ⊆ ub := by
    intro c hc h
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro P hp
      obtain ⟨s,hs,hp⟩ := Set.mem_sUnion.mp hp
      exact (hc hs).1 P hp
    · intro P hp Q hq hn
      obtain ⟨s,hs,hp⟩ := Set.mem_sUnion.mp hp
      obtain ⟨t,ht,hq⟩ := Set.mem_sUnion.mp hq
      rcases h.total hs ht with he | he
      · exact (hc ht).2 (he hp) hq hn
      · exact (hc hs).2 hp (he hq) hn
  obtain ⟨Y, hy, hm⟩ := zorn_subset F hchain
  refine ⟨R,Y,ho,?_,hy⟩
  by_contra hn
  let S := {i | ∃ P ∈ Y, i ∈ P}
  have hs : #S ≤ aleph 1 := small_cover S Y (fun P => ↑P) (le_of_not_gt hn)
    (fun _ _ => mk_le_aleph0.trans (aleph0_le_aleph _)) (fun _ h => h)
  obtain ⟨P,hp,hnot⟩ := ha S hs
  have hd : ∀ Q ∈ Y, Disjoint P Q :=
    fun Q hq => Finset.disjoint_left.mpr fun i hi h => hnot i hi ⟨Q,hq,h⟩
  have hin : insert P Y ∈ F := by
    constructor
    · intro A hA
      rcases Set.mem_insert_iff.mp hA with rfl | hA
      · exact hp
      · exact hy.1 A hA
    · intro A hA B hB hne
      rcases Set.mem_insert_iff.mp hA with hAP | ha
      · subst A
        exact hd B ((Set.mem_insert_iff.mp hB).resolve_left (Ne.symm hne))
      · rcases Set.mem_insert_iff.mp hB with hBP | hb
        · subst B
          exact (hd A ha).symm
        · exact hy.2 ha hb hne
  have hmem : P ∈ Y := hm hin (Set.subset_insert P Y) (Set.mem_insert P Y)
  obtain ⟨i,hi⟩ := hp.1
  exact hnot i hi ⟨P,hmem,hi⟩

variable {ρ : I → Set L} {c : I → I → Code L}
  {X : Set (Vec (Gamma I))} {R P Q : Finset I} {o : I}

lemma get_covers (ρ : I → Set L) (hρ : Function.Injective ρ)
    (c : I → I → Code L) (R P : Finset I) : ∃ D, Covers ρ c R P D := by
  classical
  obtain ⟨D, hd⟩ := separate_tags ρ hρ (R ∪ P)
  let E := D ∪ (R ∪ P).biUnion (fun x => P.biUnion (fun y => keys (c x y)))
  have he (x : I) : (tag ρ E x ∩ D) = tag ρ D x := by
    ext t
    simp [tag, E]
    tauto
  refine ⟨E, fun x hx y hy h => hd hx hy ?_, fun x hx y hy z hz => ?_⟩
  · rw [← he x, h, he]
  · exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_biUnion.mpr ⟨y,hy,hz⟩⟩)

lemma Bud.row (h : Bud X R P) :
    ∃ (n : ℕ) (pt : Fin n → Gamma I) (μ : Fin n → K), Row X R P pt μ := by
  classical
  obtain ⟨_, _, v,hv,w,hw,hn,h⟩ := h
  let d := v-w
  let n := Fintype.card ↥d.support
  let e : Fin n ≃ ↥d.support := (Fintype.equivFin _).symm
  let pt := fun i => (e i).val
  obtain ⟨a,ha⟩ : (v-w).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (sub_ne_zero.mpr hn)
  refine ⟨n,pt,fun i => d (pt i), ⟨e.symm ⟨a,ha⟩⟩, ?_, ?_, ?_, v,hv,w,hw,?_⟩
  · exact fun i j he => e.injective (Subtype.ext he)
  · exact fun i => Finsupp.mem_support_iff.mp (e i).property
  · exact fun i => h _ (e i).property
  · change d = _
    calc
      d = ∑ a ∈ d.support, Finsupp.single a (d a) := (Finsupp.sum_single d).symm
      _ = ∑ a : ↥d.support, Finsupp.single a.val (d a.val) := by
        rw [← Finset.sum_attach] <;> rfl
      _ = _ := (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

lemma get_pattern (ρ : I → Set L) (c : I → I → Code L) (o : I)
    (hi : #I = aleph 2) (hl : #L = aleph 1) (hor : Initial I) (hρ : Function.Injective ρ)
    (X : Set (Vec (Gamma I))) (hx : Big X) :
    Nonempty (Pattern ρ c o X) := by
  classical
  have hL : ℵ₀ ≤ #L := by rw [hl]; exact aleph0_le_aleph _
  letI : Infinite L := Cardinal.infinite_iff.mpr hL
  have hf : #(Finset L) ≤ aleph 1 := (mk_finset_of_infinite L).le.trans hl.le
  have hw : #(List (Word L)) ≤ aleph 1 := by
    unfold Word
    rw [mk_list_eq_max, mk_list_eq_max]
    exact max_le (aleph0_le_aleph _) (max_le (aleph0_le_aleph _)
      (countable_factor (aleph0_le_aleph _) hf))
  obtain ⟨R,Y,ho,hy,hbud,hd⟩ := buds o hi hor X hx
  choose D hD using get_covers ρ hρ c R
  obtain ⟨Y₁, d, hy₁, hs₁, he₁⟩ := thin hy D hf
  have hrow : ∀ P ∈ Y₁, ∃ n, ∃ (pt : Fin n → Gamma I) (μ : Fin n → K), Row X R P pt μ :=
    fun P hp => (hbud P (hs₁ hp)).row
  choose! N hN using hrow
  obtain ⟨Y₂, n, hy₂, hs₂, he₂⟩ := thin_count hy₁ N
  have hx₂ : ∀ P ∈ Y₂, ∃ (pt : Fin n → Gamma I) (μ : Fin n → K), Row X R P pt μ := by
    intro P hp
    rw [← he₂ P hp]
    exact hN P (hs₂ hp)
  choose! pt μ hr using hx₂
  let a := fun P i (x : R) => pt P i x.val
  let b := fun P i => pet ρ d P (pt P i)
  let s := fun P i => signAt (-(pt P i)) (tip o P (pt P i))
  obtain ⟨Y₃, z, hy₃, hs₃, he₃⟩ := thin_count hy₂ (fun P => (μ P, a P, s P))
  obtain ⟨Y₄, t, hy₄, hs₄, he₄⟩ := thin hy₃ (fun P => List.ofFn (b P)) hw
  obtain ⟨P₀,h₀,_⟩ := hy₄.two
  have sub : Y₄ ⊆ Y₁ := fun _ h => hs₂ (hs₃ (hs₄ h))
  refine ⟨{ R := R, ho := ho, Y := Y₄, big := hy₄,
            apart := fun _ hp _ hq hn => hd (hs₁ (sub hp)) (hs₁ (sub hq)) hn
            ne := fun P hp => (hbud P (hs₁ (sub hp))).1
            bef := fun P hp => (hbud P (hs₁ (sub hp))).2.1
            D := d, cov := ?_, n := n, pt := pt, μ := z.1, row := ?_,
            a := z.2.1, b := b P₀, s := z.2.2, sign := ?_, root := ?_, leaf := ?_ }⟩
  · intro P hp
    rw [← he₁ P (sub hp)]
    exact hD P
  · intro P hp
    have he : μ P = z.1 := congrArg Prod.fst (he₃ P (hs₄ hp))
    rw [← he]
    exact hr P (hs₃ (hs₄ hp))
  · intro P hp i
    have he : s P = z.2.2 := congrArg (fun v => v.2.2) (he₃ P (hs₄ hp))
    exact congrFun he i
  · intro P hp i x
    have he : a P = z.2.1 := congrArg (fun v => v.2.1) (he₃ P (hs₄ hp))
    exact congrFun (congrFun he i) x
  · intro P hp i
    have he : b P = b P₀ := List.ofFn_injective ((he₄ P hp).trans (he₄ P₀ h₀).symm)
    exact congrFun he i

def times (s : ℤ) (b : Word L) : Word L := b.map (fun p => (p.1, s * p.2))

lemma times_app (s : ℤ) (a b : Word L) : times s (a ++ b) = times s a ++ times s b :=
  List.map_append

lemma times_one (b : Word L) : times 1 b = b := by simp [times]

lemma times_mul (s t : ℤ) (b : Word L) : times s (times t b) = times (s*t) b := by
  simp [times, Function.comp_def, mul_assoc]

def tags (b : Word L) := b.map Prod.fst

lemma tags_times (s : ℤ) (b : Word L) : tags (times s b) = tags b := by
  simp [tags, times, Function.comp_def]

lemma piece_mem {D : Finset L} {f : I → ℤ} {t : Finset L} {z : ℤ} :
    (t,z) ∈ piece ρ D P f ↔ ∃ x ∈ P, tag ρ D x = t ∧ f x = z := by
  simp [piece]

lemma mem_tags {D : Finset L} {f : I → ℤ} {t : Finset L} :
    t ∈ tags (piece ρ D P f) ↔ ∃ x ∈ P, tag ρ D x = t := by
  simp [piece, tags, Function.comp_def]

lemma piece_nodup {D : Finset L} (f : I → ℤ)
    (h : Set.InjOn (tag ρ D) ↑P) : (tags (piece ρ D P f)).Nodup := by
  simp only [tags, piece, List.map_map, Function.comp_def]
  apply List.Nodup.map_on _ (Finset.sort_nodup _ _)
  intro x hx y hy he
  exact h (by simpa using hx) (by simpa using hy) he

lemma sort_append (h : Before P Q) :
    ((P ∪ Q).sort (· ≤ ·)) = P.sort (· ≤ ·) ++ Q.sort (· ≤ ·) := by
  have strict (A : Finset I) : (A.sort (· ≤ ·)).Pairwise (· < ·) := by
    exact (Finset.sortedLT_sort A).pairwise
  have hsort : (P.sort (· ≤ ·) ++ Q.sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    exact ⟨strict P, strict Q,
      fun x hx y hy => h x (by simpa using hx) y (by simpa using hy)⟩
  apply List.Pairwise.eq_of_mem_iff (strict (P ∪ Q)) hsort
  intro x
  simp

lemma piece_append (ρ : I → Set L) (D : Finset L) (f : I → ℤ) (h : Before P Q) :
    piece ρ D (P ∪ Q) f = piece ρ D P f ++ piece ρ D Q f := by
  simp only [piece, sort_append h, List.map_append]

lemma piece_congr (ρ : I → Set L) (D : Finset L) (A : Finset I)
    {f g : I → ℤ} (h : ∀ x ∈ A, f x = g x) :
    piece ρ D A f = piece ρ D A g := by
  apply List.map_congr_left
  intro x hx
  rw [h x (by simpa using hx)]

lemma times_piece (ρ : I → Set L) (D : Finset L) (A : Finset I)
    (s : ℤ) (f : I → ℤ) :
    times s (piece ρ D A f) = piece ρ D A (fun x => s * f x) := by
  simp [times, piece, Function.comp_def]

lemma cut_pattern {d e : Gamma I} {y z : I} {D E : Finset L}
    (h : patternList ρ D d y = patternList ρ D e z) (he : E ⊆ D) :
    patternList ρ E d y = patternList ρ E e z := by
  classical
  let cut : Finset L × ℤ → Finset L × ℤ := fun p => (p.1 ∩ E, p.2)
  have ht (x : I) : tag ρ D x ∩ E = tag ρ E x := by
    ext t
    simp only [tag, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨he h.1,h.2⟩,h.1⟩⟩
  have hc (a : Gamma I) (i : I) : patternList ρ E a i = (patternList ρ D a i).map cut := by
    simp [patternList, cut, Function.comp_def, ht]
  rw [hc d, hc e, h]

/- Root tags cannot occur on a petal. After splitting off the root,
each of the two matching sides has distinct tags and is bounded in
length by one target copy. Their lengths must sum to two copies. -/
set_option maxHeartbeats 900000 in
lemma split_word {r t a b u v : Word L}
    (h : r ++ (a ++ b) = t ++ (u ++ v))
    (hr : ∀ x ∈ tags r, x ∉ tags u ∧ x ∉ tags v)
    (ht : ∀ x ∈ tags t, x ∉ tags a ∧ x ∉ tags b)
    (ha : (tags a).Nodup) (hb : (tags b).Nodup)
    (hu : tags u = tags v) :
    r = t ∧ a = u ∧ b = v := by
  classical
  have bound (s t w z : Word L) (he : s ++ w = t ++ z)
      (hsep : ∀ x ∈ tags s, x ∉ tags z) : s.length ≤ t.length := by
    let q := fun x : Finset L × ℤ => decide (x.1 ∈ tags s)
    have h1 : s.filter q = s := List.filter_eq_self.mpr fun x hx =>
      decide_eq_true (List.mem_map.mpr ⟨x,hx,rfl⟩)
    have h2 : z.filter q = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have hn : x.1 ∉ tags s := fun hm => hsep x.1 hm (List.mem_map.mpr ⟨x,hx,rfl⟩)
      simp [q, hn]
    have hh := congrArg (List.filter q) he
    rw [List.filter_append, List.filter_append, h1, h2, List.append_nil] at hh
    have hl := congrArg List.length hh
    rw [List.length_append] at hl
    have hle := List.length_filter_le q t
    omega
  have hr' := bound _ _ _ _ h (fun x hx => by simpa [tags] using hr x hx)
  have ht' := bound _ _ _ _ h.symm (fun x hx => by simpa [tags] using ht x hx)
  obtain ⟨hrt, he⟩ := List.append_inj h (le_antisymm hr' ht')
  have het : tags a ++ tags b = tags u ++ tags v := by
    simpa [tags] using congrArg tags he
  rw [← hu] at het
  have sub : ∀ x ∈ tags a ++ tags b, x ∈ tags u := by
    intro x hx
    rw [het] at hx
    simpa using hx
  have h₁ := ha.length_le_of_subset (show tags a ⊆ tags u from
    fun _ h => sub _ (List.mem_append_left _ h))
  have h₂ := hb.length_le_of_subset (show tags b ⊆ tags u from
    fun _ h => sub _ (List.mem_append_right _ h))
  have h₃ := congrArg List.length hu
  have h₄ := congrArg List.length he
  simp only [tags, List.length_map, List.length_append] at h₁ h₂ h₃ h₄
  exact ⟨hrt, List.append_inj he (by omega)⟩

/- Keep coefficient one at r. For each new coordinate, attach a
weight larger than the full spread of the previous finite image. -/
set_option maxHeartbeats 900000 in
lemma heights {J : Type u} {n : ℕ} (a : Fin n → J → ℤ) (r : J) [Finite J] [DecidableEq J] :
    ∃ e : (J → ℤ) →+ ℤ, e (fun x => if x = r then 1 else 0) = 1 ∧
      ∀ i j, e (a i) = e (a j) → a i = a j := by
  classical
  let h : J → ℤ := fun x => if x = r then 1 else 0
  have hh (S : Finset J) : ∃ e : (J → ℤ) →+ ℤ, e h = 1 ∧
      ∀ i j, e (a i) = e (a j) → a i r = a j r ∧ ∀ x ∈ S, a i x = a j x := by
    induction S using Finset.induction_on with
    | empty =>
      let e : (J → ℤ) →+ ℤ :=
        { toFun := fun v => v r
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have he : e h = 1 := by
        change (if r = r then (1 : ℤ) else 0) = 1
        simp
      exact ⟨e, he, fun i j eq => ⟨eq, by simp⟩⟩
    | @insert x S _ ih =>
      obtain ⟨e, he, hin⟩ := ih
      by_cases hx : x = r
      · refine ⟨e, he, fun i j eq => ⟨(hin i j eq).1, fun y hy => ?_⟩⟩
        rcases Finset.mem_insert.mp hy with rfl | hm
        · rw [hx]; exact (hin i j eq).1
        · exact (hin i j eq).2 _ hm
      obtain ⟨m,hm⟩ := bounded_on_finset Finset.univ (fun i => (e (a i)).natAbs)
      let M : ℤ := 2 * (m : ℤ) + 1
      let g : (J → ℤ) →+ ℤ :=
        { toFun := fun v => e v + M * v x
          map_zero' := by simp
          map_add' := by intro v w; simp [mul_add]; ring }
      have hg : g h = 1 := by
        change e h + M * h x = 1
        rw [he]; simp [h,hx]
      refine ⟨g, hg, fun i j eq => ?_⟩
      change e (a i) + M * a i x = e (a j) + M * a j x at eq
      have hi := hm i (Finset.mem_univ _)
      have hj := hm j (Finset.mem_univ _)
      have pos : 0 < M := by unfold M; omega
      have heq : a i x = a j x := by
        rcases lt_trichotomy (a i x) (a j x) with hlt | heq | hgt
        · have ht := mul_le_mul_of_nonneg_left (show a i x + 1 ≤ a j x by omega) pos.le
          rw [mul_add, mul_one] at ht
          unfold M at *
          omega
        · exact heq
        · have ht := mul_le_mul_of_nonneg_left (show a j x + 1 ≤ a i x by omega) pos.le
          rw [mul_add, mul_one] at ht
          unfold M at *
          omega
      rw [heq] at eq
      obtain ⟨er, es⟩ := hin i j (add_right_cancel eq)
      refine ⟨er, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact heq
      · exact es _ hy
  letI := Fintype.ofFinite J
  obtain ⟨e, he, hin⟩ := hh Finset.univ
  exact ⟨e, he, fun i j eq => funext fun x => (hin i j eq).2 x (Finset.mem_univ _)⟩

lemma finite_labels {n : ℕ} (b : Fin n → T) :
    ∃ f : Fin n → List ℤ, ∀ i j, f i = f j ↔ b i = b j := by
  classical
  let V := Set.range b
  letI : Fintype V := (Set.finite_range b).fintype
  let e := Fintype.equivFin V
  let g : Fin n → V := fun i => ⟨b i, i, rfl⟩
  refine ⟨fun i => [((e (g i)).val : ℤ)], fun i j => ?_⟩
  simp only [List.cons.injEq, Nat.cast_inj, and_true]
  exact ⟨fun h => congrArg Subtype.val (e.injective (Fin.ext h)),
    fun h => congrArg (fun v => (e v).val) (show g i = g j from Subtype.ext h)⟩

lemma read_piece {D : Finset L} {A : Finset I} {f : I → ℤ}
    (hin : Set.InjOn (tag ρ D) ↑R) (hsub : A ⊆ R) (x : I) (hx : x ∈ R) (z : ℤ) :
    (tag ρ D x, z) ∈ piece ρ D A f ↔ x ∈ A ∧ f x = z := by
  rw [piece_mem]
  constructor
  · rintro ⟨y, hy, ht, hz⟩
    obtain rfl : y = x := hin (hsub hy) hx ht
    exact ⟨hy,hz⟩
  · exact fun h => ⟨x,h.1,rfl,h.2⟩

lemma active_sub (P : Finset I) (a : Gamma I) : Active P a ⊆ P :=
  fun _ h => (Finset.mem_filter.mp h).2

lemma act_iff {x : I} {a : Gamma I} : x ∈ Active P a ↔ x ∈ P ∧ a x ≠ 0 := by
  simp [Active, Finsupp.mem_support_iff, and_comm]

lemma piece_faithful {D : Finset L} {A B : Finset I} {f g : I → ℤ}
    (hin : Set.InjOn (tag ρ D) ↑R)
    (ha : ∀ x, x ∈ A ↔ x ∈ R ∧ f x ≠ 0) (hb : ∀ x, x ∈ B ↔ x ∈ R ∧ g x ≠ 0)
    (he : piece ρ D A f = piece ρ D B g) : ∀ x ∈ R, f x = g x := by
  intro x hx
  have e (z : ℤ) : x ∈ A ∧ f x = z ↔ x ∈ B ∧ g x = z := by
    rw [← read_piece (f := f) hin (show A ⊆ R from fun x h => ((ha x).mp h).1) x hx,
        ← read_piece (f := g) hin (show B ⊆ R from fun x h => ((hb x).mp h).1) x hx, he]
  by_cases hf : f x = 0
  · by_cases hg : g x = 0
    · exact hf.trans hg.symm
    · exact ((e _).mpr ⟨(hb x).mpr ⟨hx,hg⟩,rfl⟩).2
  · exact ((e _).mp ⟨(ha x).mpr ⟨hx,hf⟩,rfl⟩).2.symm

namespace Pattern

variable (B : Pattern ρ c o X)

def unit (x : B.R) : ℤ := if x = (⟨o,B.ho⟩ : B.R) then 1 else 0

def vec (i j : Fin B.n) : B.R → ℤ := B.unit + B.a i - B.a j

def rv (i j : Fin B.n) (x : I) : ℤ :=
  if hx : x ∈ B.R then B.vec i j ⟨x,hx⟩ else 0

def stem (i j : Fin B.n) := B.R.filter (fun x => B.rv i j x ≠ 0)

def tw (i : Fin B.n) (P : Finset I) := Active P (B.pt P i)

def diff (P Q : Finset I) (i j : Fin B.n) : Gamma I :=
  Finsupp.single o 1 + B.pt P i - B.pt Q j

def rwrd (i j : Fin B.n) := piece ρ B.D (B.stem i j) (B.rv i j)

/- Concatenated word before sign normalization. -/
def raw (i j : Fin B.n) := B.rwrd i j ++ (B.b i ++ times (-1) (B.b j))

def last (Q : Finset I) (j : Fin B.n) := tip o Q (B.pt Q j)

lemma stem_sub (i j) : B.stem i j ⊆ B.R := Finset.filter_subset _ _

lemma tw_sub (i) (P) : B.tw i P ⊆ P := active_sub _ _

lemma tw_ne (hp : P ∈ B.Y) (i) : (B.tw i P).Nonempty :=
  ((B.row P hp).2.2.2.1 i).2

lemma tw_support (hp : P ∈ B.Y) (i) : (B.pt P i).support ⊆ B.R ∪ P :=
  ((B.row P hp).2.2.2.1 i).1

lemma out (hp : P ∈ B.Y) (i) {x : I} (hr : x ∉ B.R) (hx : x ∉ P) : B.pt P i x = 0 := by
  by_contra hn
  exact (Finset.mem_union.mp (B.tw_support hp i (Finsupp.mem_support_iff.mpr hn))).elim hr hx

lemma notroot (hp : P ∈ B.Y) {x} (hx : x ∈ P) : x ∉ B.R :=
  fun hr => lt_irrefl x (B.bef P hp x hr x hx)

lemma eval_root (hp : P ∈ B.Y) (hq : Q ∈ B.Y) (i j) (x) (hx : x ∈ B.R) :
    B.diff P Q i j x = B.rv i j x := by
  simp only [diff, Finsupp.sub_apply, Finsupp.add_apply, rv, dif_pos hx, vec,
    Pi.sub_apply, Pi.add_apply, B.root P hp i ⟨x,hx⟩, B.root Q hq j ⟨x,hx⟩]
  simp [unit, Finsupp.single_apply, eq_comm]

lemma eval_left (hp : P ∈ B.Y) (hq : Q ∈ B.Y) (hb : Before P Q)
    (i j) (x) (hx : x ∈ P) : B.diff P Q i j x = B.pt P i x := by
  have hr := B.notroot hp hx
  have ho : o ≠ x := fun h => hr (h ▸ B.ho)
  have hz := B.out hq j hr (fun h => lt_irrefl x (hb x hx x h))
  simp [diff, Finsupp.single_apply, ho, hz]

lemma eval_right (hp : P ∈ B.Y) (hq : Q ∈ B.Y) (hb : Before P Q)
    (i j) (x) (hx : x ∈ Q) : B.diff P Q i j x = -(B.pt Q j x) := by
  have hr := B.notroot hq hx
  have ho : o ≠ x := fun h => hr (h ▸ B.ho)
  have hz := B.out hp i hr (fun h => lt_irrefl x (hb x h x hx))
  simp [diff, Finsupp.single_apply, ho, hz]

lemma support (hp : P ∈ B.Y) (hq : Q ∈ B.Y) (hb : Before P Q) (i j) :
    (B.diff P Q i j).support = B.stem i j ∪ (B.tw i P ∪ B.tw j Q) := by
  ext x
  simp only [Finsupp.mem_support_iff, Finset.mem_union, stem, Finset.mem_filter, tw, act_iff]
  by_cases h : x ∈ B.R
  · have hn : x ∉ P := fun t => B.notroot hp t h
    have hn' : x ∉ Q := fun t => B.notroot hq t h
    simp [h,hn,hn',B.eval_root hp hq i j x h]
  by_cases hx : x ∈ P
  · have hn : x ∉ Q := fun t => lt_irrefl x (hb x hx x t)
    simp [h,hx,hn,B.eval_left hp hq hb i j x hx]
  by_cases hy : x ∈ Q
  · simp [h,hx,hy,B.eval_right hp hq hb i j x hy]
  have ho : o ≠ x := fun he => h (he ▸ B.ho)
  simp [diff, h,hx,hy,Finsupp.single_apply,ho,B.out hp i h hx,B.out hq j h hy]

lemma last_mem (hq : Q ∈ B.Y) (j) : B.last Q j ∈ B.tw j Q := by
  have hn := B.tw_ne hq j
  unfold tw at hn
  simp only [last, tip, dif_pos hn]
  exact Finset.max'_mem _ _

lemma last_Q (hq : Q ∈ B.Y) (j) : B.last Q j ∈ Q :=
  B.tw_sub j Q (B.last_mem hq j)

lemma ne_support (hp : P ∈ B.Y) (hq : Q ∈ B.Y) (hb : Before P Q) (i j) :
    (B.diff P Q i j).support.Nonempty := by
  rw [B.support hp hq hb]
  exact ⟨_,Finset.mem_union_right _ (Finset.mem_union_right _ (B.last_mem hq j))⟩

lemma max_support (hp : P ∈ B.Y) (hq : Q ∈ B.Y) (hb : Before P Q)
    (i j) (e : (B.diff P Q i j).support.Nonempty) :
    (B.diff P Q i j).support.max' e = B.last Q j := by
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    rw [B.support hp hq hb] at hx
    rcases Finset.mem_union.mp hx with hm | hm
    · exact (B.bef Q hq x (B.stem_sub i j hm) _ (B.last_Q hq j)).le
    rcases Finset.mem_union.mp hm with ht | ht
    · exact (hb x (B.tw_sub i P ht) _ (B.last_Q hq j)).le
    · have hn := B.tw_ne hq j
      unfold tw at hn
      simp only [last, tip, dif_pos hn]
      exact Finset.le_max' _ _ ht
  · apply Finset.le_max'
    rw [B.support hp hq hb]
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (B.last_mem hq j))

lemma sign_diff (hp : P ∈ B.Y) (hq : Q ∈ B.Y) (hb : Before P Q) (i j) :
    signAt (B.diff P Q i j) (B.last Q j) = B.s j := by
  rw [← B.sign Q hq j]
  simp only [signAt, B.eval_right hp hq hb i j _ (B.last_Q hq j), Finsupp.neg_apply] <;> rfl

lemma s_cases (j) : B.s j = 1 ∨ B.s j = -1 := by
  obtain ⟨Q,hq,_⟩ := B.big.two
  have hn := (act_iff.mp (B.last_mem hq j)).2
  rw [← B.sign Q hq j]
  change signAt _ (B.last Q j) = _ ∨ signAt _ (B.last Q j) = _
  simp only [signAt, Finsupp.neg_apply]
  split_ifs <;> omega

set_option maxHeartbeats 900000 in
lemma pattern_eq (hp : P ∈ B.Y) (hq : Q ∈ B.Y) (hb : Before P Q) (i j) :
    patternList ρ B.D (B.diff P Q i j) (B.last Q j) = times (B.s j) (B.raw i j) := by
  have h₁ : Before (B.stem i j) (B.tw i P ∪ B.tw j Q) := by
    intro x hx y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact B.bef P hp x (B.stem_sub i j hx) y (B.tw_sub i P hy)
    · exact B.bef Q hq x (B.stem_sub i j hx) y (B.tw_sub j Q hy)
  have h₂ : Before (B.tw i P) (B.tw j Q) :=
    fun x hx y hy => hb x (B.tw_sub i P hx) y (B.tw_sub j Q hy)
  change piece ρ B.D (B.diff P Q i j).support (fun x =>
    signAt (B.diff P Q i j) (B.last Q j) * B.diff P Q i j x) = _
  rw [B.sign_diff hp hq hb, ← times_piece]
  apply congrArg (times (B.s j))
  rw [B.support hp hq hb, piece_append _ _ _ h₁, piece_append _ _ _ h₂]
  unfold raw rwrd
  rw [← B.leaf P hp i, ← B.leaf Q hq j]
  unfold pet
  rw [times_piece]
  refine congrArg₂ List.append ?_ (congrArg₂ List.append ?_ ?_)
  · exact piece_congr _ _ _ (fun x hx => B.eval_root hp hq i j x (B.stem_sub i j hx))
  · exact piece_congr _ _ _ (fun x hx => B.eval_left hp hq hb i j x (B.tw_sub i P hx))
  · apply piece_congr
    intro x hx
    rw [B.eval_right hp hq hb i j x (B.tw_sub j Q hx), neg_one_mul]

lemma unique (i j) (ha : B.a i = B.a j) (hb : B.b i = B.b j) : i = j := by
  obtain ⟨P,hp,_⟩ := B.big.two
  have hin : Set.InjOn (tag ρ B.D) ↑P := (B.cov P hp).1.mono
    (fun _ hx => Finset.mem_union_right _ hx)
  rw [← B.leaf P hp i, ← B.leaf P hp j] at hb
  have h := piece_faithful (f := B.pt P i) (g := B.pt P j) hin
    (fun _ => act_iff) (fun _ => act_iff) hb
  apply (B.row P hp).2.1
  ext x
  by_cases hr : x ∈ B.R
  · exact (B.root P hp i ⟨x,hr⟩).trans
      ((congrFun ha ⟨x,hr⟩).trans (B.root P hp j ⟨x,hr⟩).symm)
  by_cases hx : x ∈ P
  · exact h x hx
  · rw [B.out hp i hr hx, B.out hp j hr hx]

lemma nodup (i) : (tags (B.b i)).Nodup := by
  obtain ⟨P,hp,_⟩ := B.big.two
  rw [← B.leaf P hp i]
  exact piece_nodup _ ((B.cov P hp).1.mono (fun _ hx =>
    Finset.mem_union_right _ (B.tw_sub i P hx)))

lemma sep (i j k) (t) (ht : t ∈ tags (B.rwrd i j)) : t ∉ tags (B.b k) := by
  obtain ⟨P,hp,_⟩ := B.big.two
  rw [← B.leaf P hp k]
  intro hm
  obtain ⟨x,hx,he⟩ := mem_tags.mp ht
  obtain ⟨y,hy,he'⟩ := mem_tags.mp hm
  have hr := B.stem_sub i j hx
  have hy' := B.tw_sub k P hy
  have heq := (B.cov P hp).1 (Finset.mem_union_left _ hr)
    (Finset.mem_union_right _ hy') (he.trans he'.symm)
  exact (B.bef P hp x hr y hy').ne heq

lemma recover_root {i j k l : Fin B.n} {s : ℤ} (hs : s ≠ 0)
    (he : B.rwrd k l = times s (B.rwrd i j)) :
    ∀ x, B.vec k l x = s * B.vec i j x := by
  obtain ⟨P,hp,_⟩ := B.big.two
  have hin : Set.InjOn (tag ρ B.D) ↑B.R := (B.cov P hp).1.mono
    (fun _ hx => Finset.mem_union_left _ hx)
  unfold rwrd at he
  rw [times_piece] at he
  have heq := piece_faithful (A := B.stem k l) (B := B.stem i j)
    (f := B.rv k l) (g := fun x => s * B.rv i j x)
    hin (fun _ => Finset.mem_filter) (by intro x; simp [stem, hs]) he
  intro x
  simpa [rv, x.property] using heq x x.property

set_option maxHeartbeats 900000 in
lemma recover_raw {i j k l : Fin B.n} (hij : B.b i = B.b j)
    {s : ℤ} (hs : s ≠ 0) (he : B.raw k l = times s (B.raw i j)) :
    B.b k = B.b l ∧ B.b k = times s (B.b i) ∧
    ∀ x, B.vec k l x = s * B.vec i j x := by
  unfold raw at he
  rw [times_app, times_app] at he
  obtain ⟨hr,ha,hb⟩ := split_word he
    (by intro t ht; simp only [tags_times]; exact ⟨B.sep k l i t ht, B.sep k l j t ht⟩)
    (by intro t ht; rw [tags_times] at ht; rw [tags_times]
        exact ⟨B.sep i j k t ht, B.sep i j l t ht⟩)
    (B.nodup k) (by rw [tags_times]; exact B.nodup l)
    (by simp only [tags_times,hij])
  have hb' := congrArg (times (-1)) hb
  rw [times_mul, times_mul, times_mul, show (-1 : ℤ) * -1 = 1 by decide,
    show (-1 : ℤ) * s * -1 = s by ring, times_one] at hb'
  exact ⟨ha.trans (by rw [hij, hb']),ha,B.recover_root hs hr⟩

lemma recover {i j k l : Fin B.n} (hij : B.b i = B.b j)
    (he : times (B.s l) (B.raw k l) = times (B.s j) (B.raw i j)) :
    B.b k = B.b l ∧ ((B.b k = B.b i ∧ B.vec k l = B.vec i j) ∨
      B.vec k l = -B.vec i j) := by
  have h := congrArg (times (B.s l)) he
  rw [times_mul, times_mul, show B.s l * B.s l = 1 by
    rcases B.s_cases l with e|e <;> rw [e] <;> norm_num, times_one] at h
  have ht : B.s l * B.s j = 1 ∨ B.s l * B.s j = -1 := by
    rcases B.s_cases l with hl | hl <;> rcases B.s_cases j with hj | hj <;>
      simp [hl,hj]
  rcases ht with ht | ht
  · rw [ht] at h
    obtain ⟨hb,hb',ha⟩ := B.recover_raw hij one_ne_zero h
    rw [times_one] at hb'
    exact ⟨hb,Or.inl ⟨hb',funext fun x => by rw [ha,one_mul]⟩⟩
  · rw [ht] at h
    obtain ⟨hb,_,ha⟩ := B.recover_raw hij (by decide) h
    exact ⟨hb,Or.inr (funext fun x => by rw [ha,neg_one_mul] <;> rfl)⟩

/- The zero-based index of the first active early position is
the number of active root positions. -/
def test (i j : Fin B.n) : Code L :=
  some (B.D, times (B.s j) (B.raw i j), (B.stem i j).card)

lemma cross_set (hp : P ∈ B.Y) (hq : Q ∈ B.Y) (hb : Before P Q) (i j) :
    (B.diff P Q i j).support.filter (· ∈ P) = B.tw i P := by
  ext x
  rw [Finset.mem_filter, Finsupp.mem_support_iff, tw, act_iff]
  by_cases hx : x ∈ P <;> simp [hx]
  rw [B.eval_left hp hq hb i j x hx]

set_option maxHeartbeats 900000 in
lemma cross_nonzero (hp : P ∈ B.Y) (hq : Q ∈ B.Y) (hb : Before P Q) (i j) :
    Cross ρ P (B.diff P Q i j) (B.test i j) ≠ 0 := by
  classical
  unfold Cross
  rw [dif_pos (B.ne_support hp hq hb i j), B.max_support hp hq hb, B.cross_set hp hq hb]
  let x := (B.tw i P).min' (B.tw_ne hp i)
  have hx : x ∈ B.tw i P := Finset.min'_mem _ _
  have low (t) (ht : t ∈ B.tw i P) :
      B.stem i j ⊆ (B.diff P Q i j).support.filter (· < t) := by
    intro y hy
    rw [B.support hp hq hb]
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hy,
      B.bef P hp y (B.stem_sub i j hy) t (B.tw_sub i P ht)⟩
  have hmin : (B.diff P Q i j).support.filter (· < x) = B.stem i j := by
    refine Finset.Subset.antisymm ?_ (low x hx)
    intro y hy
    obtain ⟨hy, hlt⟩ := Finset.mem_filter.mp hy
    rw [B.support hp hq hb] at hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (hlt.not_ge (Finset.min'_le _ _ hy)).elim
    · exact (hlt.asymm (hb x (B.tw_sub i P hx) y (B.tw_sub j Q hy))).elim
  rw [Finset.sum_eq_single_of_mem x hx]
  · have hlt := hb _ (B.tw_sub i P hx) _ (B.last_Q hq j)
    simp only [test, contribution, hlt, hmin, B.pattern_eq hp hq hb, and_self, if_true,
      B.sign_diff hp hq hb]
    rcases B.s_cases j with he | he <;> simp [he]
  · intro y hy hyx
    have hlt : x < y := lt_of_le_of_ne (Finset.min'_le _ _ hy) hyx.symm
    have hsmall : (B.stem i j).card < ((B.diff P Q i j).support.filter (· < y)).card := by
      apply Finset.card_lt_card
      refine ⟨low y hy, fun h => B.notroot hp (B.tw_sub i P hx) (B.stem_sub i j (h ?_))⟩
      rw [B.support hp hq hb]
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_union_left _ hx),hlt⟩
    simp [test, contribution,hsmall.ne']

lemma cross_necessary (hp : P ∈ B.Y) (hq : Q ∈ B.Y) (hb : Before P Q)
    (i j k l) (hn : Cross ρ P (B.diff P Q k l) (B.test i j) ≠ 0) :
    times (B.s l) (B.raw k l) = times (B.s j) (B.raw i j) := by
  classical
  by_contra h
  apply hn
  unfold Cross
  rw [dif_pos (B.ne_support hp hq hb k l), B.max_support hp hq hb]
  apply Finset.sum_eq_zero
  intro x _
  simp [test, contribution, B.pattern_eq hp hq hb, h]

lemma rest_set (hp : P ∈ B.Y) (hq : Q ∈ B.Y) (hb : Before P Q) (i j) :
    (B.diff P Q i j).support.filter (· ∉ P) = B.stem i j ∪ B.tw j Q := by
  ext x
  rw [B.support hp hq hb, Finset.mem_filter]
  simp only [Finset.mem_union]
  by_cases hx : x ∈ P
  · have h₁ : x ∉ B.stem i j := fun h => B.notroot hp hx (B.stem_sub i j h)
    have h₂ : x ∉ B.tw j Q := fun h => lt_irrefl x (hb x hx x (B.tw_sub j Q h))
    simp [h₁,h₂,hx]
  · have h₁ : x ∉ B.tw i P := fun h => hx (B.tw_sub i P h)
    simp [hx,h₁]

set_option maxHeartbeats 900000 in
lemma earlier (hp : P ∈ B.Y) (hq : Q ∈ B.Y) (hb : Before P Q) (i j)
    (x : I) (hx : x ∈ B.stem i j ∪ B.tw j Q) :
    ((B.diff P Q i j).support.filter (· < x)).card =
    ((B.stem i j ∪ B.tw j Q).filter (· < x)).card + (if x ∈ Q then (B.b i).length else 0) := by
  classical
  have he : (B.diff P Q i j).support = (B.stem i j ∪ B.tw j Q) ∪ B.tw i P := by
    rw [B.support hp hq hb]
    ext
    simp only [Finset.mem_union]; tauto
  have hd : Disjoint (B.stem i j ∪ B.tw j Q) (B.tw i P) := by
    rw [← B.rest_set hp hq hb]
    exact Finset.disjoint_left.mpr (fun y hy ht =>
      (Finset.mem_filter.mp hy).2 (B.tw_sub i P ht))
  rw [he, Finset.filter_union, Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  by_cases h : x ∈ Q
  · have h₁ : (B.tw i P).filter (· < x) = B.tw i P :=
      Finset.filter_true_of_mem (fun y hy => hb y (B.tw_sub i P hy) _ h)
    rw [if_pos h, h₁, ← B.leaf P hp i]
    simp [pet, piece, tw]
  · have hr : x ∈ B.R := B.stem_sub i j ((Finset.mem_union.mp hx).resolve_right
      (fun ht => h (B.tw_sub j Q ht)))
    have h₁ : (B.tw i P).filter (· < x) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      exact fun ht => ht.2.asymm (B.bef P hp x hr y (B.tw_sub i P ht.1))
    rw [if_neg h, h₁, Finset.card_empty]

/- Section 7.2. Fix the later block. All background contributions
are identical as the earlier block varies. Then freeze their matrix. -/
set_option maxHeartbeats 900000 in
lemma rest_eq {P' : Finset I} (hp : P ∈ B.Y) (hp' : P' ∈ B.Y) (hq : Q ∈ B.Y)
    (hb : Before P Q) (hb' : Before P' Q) (i j) :
    Rest ρ c P (B.diff P Q i j) = Rest ρ c P' (B.diff P' Q i j) := by
  classical
  unfold Rest
  simp only [dif_pos (B.ne_support hp hq hb i j), dif_pos (B.ne_support hp' hq hb' i j),
    B.max_support hp hq hb, B.max_support hp' hq hb',
    B.rest_set hp hq hb, B.rest_set hp' hq hb']
  apply Finset.sum_congr rfl
  intro x hx
  have hm : x ∈ B.R ∪ Q := (Finset.mem_union.mp hx).elim
    (fun h => Finset.mem_union_left _ (B.stem_sub i j h))
    (fun h => Finset.mem_union_right _ (B.tw_sub j Q h))
  have hkey := (B.cov Q hq).2 x hm _ (B.last_Q hq j)
  have he := (B.pattern_eq hp hq hb i j).trans (B.pattern_eq hp' hq hb' i j).symm
  cases e : c x (B.last Q j) with
  | none => simp [contribution]
  | some r =>
    obtain ⟨E,w,k⟩ := r
    rw [e] at hkey
    have he' := cut_pattern he (show E ⊆ B.D from hkey)
    simp only [contribution, B.earlier hp hq hb i j x hx, B.earlier hp' hq hb' i j x hx,
      he', B.sign_diff hp hq hb, B.sign_diff hp' hq hb']

lemma freeze :
    ∃ (Z : Set (Finset I)) (f : Fin B.n → Fin B.n → K),
      Big Z ∧ Z ⊆ B.Y ∧ ∀ P ∈ Z, ∀ Q ∈ Z, Before P Q →
        ∀ i j, Rest ρ c P (B.diff P Q i j) = f i j := by
  classical
  have ex : ∀ Q, ∃ f : Fin B.n → Fin B.n → K, Q ∈ B.Y →
      ∀ P ∈ B.Y, Before P Q → ∀ i j, Rest ρ c P (B.diff P Q i j) = f i j := by
    intro Q
    by_cases h : ∃ P ∈ B.Y, Before P Q
    · obtain ⟨P,hp,hb⟩ := h
      exact ⟨fun i j => Rest ρ c P (B.diff P Q i j),
        fun hq _ ht h => B.rest_eq ht hp hq h hb⟩
    · exact ⟨0,fun _ P hp hb => (h ⟨P,hp,hb⟩).elim⟩
  choose f hf using ex
  obtain ⟨Z, t, hz, hs, he⟩ := thin_count B.big f
  refine ⟨Z,t,hz,hs,fun P hp Q hq hb i j => ?_⟩
  rw [← he Q hq]
  exact hf Q (hs hq) P (hs hp) hb i j

include B in
set_option maxHeartbeats 900000 in
lemma frame (hi : #I = aleph 2) :
    ∃ F : Frame ρ c (Finsupp.single o 1) X, F.matched := by
  classical
  obtain ⟨Z, f, hz, hs, he⟩ := B.freeze
  obtain ⟨P₀,h₀,_⟩ := B.big.two
  have hr := B.row P₀ h₀
  let F : Frame ρ c (Finsupp.single o 1) X :=
    { blocks := Z
      many := hi.le.trans (big_iff.mp hz)
      nonempty := fun P hp => B.ne P (hs hp)
      disjoint := fun _ hp _ hq hn => B.apart (hs hp) (hs hq) hn
      n := B.n
      coeff := B.μ
      nz := hr.2.2.1
      pt := B.pt
      sub := fun P hp => (B.row P (hs hp)).2.2.2.2
      last := fun P hp Q hq hb i j e =>
        Eq.subst (motive := fun x : I => x ∈ Q)
          (B.max_support (hs hp) (hs hq) hb i j e).symm (B.last_Q (hs hq) j)
      fixed := f
      same := he }
  obtain ⟨e,hu,hin⟩ := heights B.a ⟨o,B.ho⟩
  have hu' : e B.unit = 1 := hu
  have hv (i j) : e (B.vec i j) = 1 + e (B.a i) - e (B.a j) := by
    rw [vec, map_sub, map_add, hu']
  obtain ⟨labels,hl⟩ := finite_labels B.b
  refine ⟨F, fun i => e (B.a i), labels, 1, hr.1, by decide, ?_, ?_⟩
  · intro i j ha hb
    exact B.unique i j (hin i j ha) ((hl i j).mp hb)
  · intro i j hij
    refine ⟨B.test i j, ?_⟩
    intro P hp Q hq hb
    refine ⟨B.cross_nonzero (hs hp) (hs hq) hb i j, ?_⟩
    intro k l hkl
    have hn := B.cross_necessary (hs hp) (hs hq) hb i j k l hkl
    obtain ⟨h₁,h₂⟩ := B.recover ((hl i j).mp hij) hn
    refine ⟨(hl k l).mpr h₁, ?_⟩
    rcases h₂ with ⟨hk, heq⟩ | heq
    · exact Or.inl ⟨(hl k i).mpr hk, by rw [← hv k l, ← hv i j, heq]⟩
    · exact Or.inr (by rw [← hv k l, ← hv i j, heq, map_neg])

end Pattern
end Petals

theorem checkpoint_patterns : CheckpointPatterns.{u} := by
  intro I L ord o ρ c hi hl hor hρ X hx
  exact Petals.get_pattern ρ c o hi hl hor hρ X (Petals.big_iff.mpr (hi.ge.trans hx))

theorem checkpoint_realization : CheckpointRealization.{u} := by
  intro I L ord o ρ c hi X B
  exact B.frame hi

theorem checkpoint_blocks : CheckpointBlocks.{u} :=
  blocks_of_patterns checkpoint_patterns checkpoint_realization

theorem not_main_of_stationary (hs : CheckpointStationary.{u}) :
    ¬ (type_of% @OMA.S_mo_114688.main.{u}) :=
  not_main_from_walks (walks_of_stationary hs) checkpoint_blocks

theorem not_main : ¬ (type_of% @OMA.S_mo_114688.main.{u}) :=
  not_main_of_checkpoints checkpoint_stationary checkpoint_blocks

end

end OMA.S_mo_114688
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114688.main) := OMA.S_mo_114688.not_main
