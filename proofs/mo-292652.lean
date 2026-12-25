import OMAStatements.S_mo_292652

/-!
A counterexample to the countable Boolean semi-minimality conjecture.

We construct a chain of finite Boolean groups with equivariant retractions
onto previous levels. At each step, every element outside the previous
level can be shifted so that the shift itself retracts to the identity
but the shifted element retracts to any prescribed value.

The fibers of the projections define a Hausdorff topology on the union.
A strictly coarser Hausdorff translation-invariant topology would allow
a net to converge to the identity while failing to do so at some finite
level. At the first higher level where a new coordinate appears, the
shifting property obstructs Hausdorff separation. We give the argument
using only finite intersections of open sets.
-/

namespace Retracts
noncomputable section

structure Level where
  G : Type
  group : CommGroup G
  fin : Finite G
  square : ∀ x : G, x * x = 1

instance (A : Level) : CommGroup A.G := A.group
instance (A : Level) : Finite A.G := A.fin

structure Extension (A B : Level) where
  emb : A.G →* B.G
  r : B.G → A.G
  retract : ∀ x, r (emb x) = x
  action : ∀ a z, r (emb a * z) = a * r z
  strict : ∃ z, z ∉ Set.range emb
  shift : ∀ z, z ∉ Set.range emb → ∀ a, ∃ t, r t = 1 ∧ r (t * z) = a

lemma label_exists (A : Level) :
    ∃ f : GaloisField 2 (Nat.card A.G) → A.G, f 0 = 1 ∧ Function.Surjective f := by
  classical
  let K := GaloisField 2 (Nat.card A.G)
  let _ := Fintype.ofFinite A.G
  let _ := Fintype.ofFinite K
  have h : Fintype.card A.G ≤ Fintype.card K := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    unfold K
    rw [GaloisField.card 2 _ Nat.card_pos.ne']
    exact Nat.lt_two_pow_self.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let f := Function.invFun e
  have hs : Function.Surjective f := (Function.leftInverse_invFun e.injective).surjective
  exact ⟨(Equiv.swap (f 0) 1) ∘ f,Equiv.swap_apply_left _ _,(Equiv.surjective _).comp hs⟩

lemma field_shift {K : Type} [Field K] {a b : K} (h : ¬ (a = 0 ∧ b = 0)) (c : K) :
    ∃ x y : K, x * y = 0 ∧ (x + a) * (y + b) = c := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => h ⟨ha,hb⟩
    exact ⟨c / b,0,mul_zero _,by rw [ha,add_zero,zero_add,div_mul_cancel₀ _ hb]⟩
  · exact ⟨0,c / a - b,zero_mul _,by rw [zero_add,sub_add_cancel,mul_div_cancel₀ _ ha]⟩

def enlarge (A : Level) (K : Type) [Field K] [Finite K] [CharP K 2] : Level where
  G := A.G × Multiplicative (K × K)
  group := inferInstance
  fin := inferInstance
  square := by
    rintro ⟨x,a,b⟩
    exact Prod.ext (A.square x) (Prod.ext (CharTwo.add_self_eq_zero a)
      (CharTwo.add_self_eq_zero b))

lemma ext_exists (A : Level) : ∃ B, Nonempty (Extension A B) := by
  let K := GaloisField 2 (Nat.card A.G)
  obtain ⟨f,hf,hs⟩ := label_exists A
  let r : (A.G × Multiplicative (K × K)) → A.G :=
    fun z => z.1 * f (z.2.toAdd.1 * z.2.toAdd.2)
  refine ⟨enlarge A K,⟨MonoidHom.inl A.G (Multiplicative (K × K)),r,?_,?_,?_,?_⟩⟩
  · intro x
    change x * f (0 * 0) = x
    rw [zero_mul,hf,mul_one]
  · rintro x ⟨a,b,c⟩
    change x * a * f ((0+b) * (0+c)) = x * (a * f (b*c))
    rw [zero_add,zero_add,mul_assoc]
  · refine ⟨(1,Multiplicative.ofAdd (1,0)),?_⟩
    rintro ⟨x,h⟩
    exact zero_ne_one (α := K) (congrArg (fun z : A.G × Multiplicative (K × K) =>
      z.2.toAdd.1) h)
  · rintro ⟨x,a,b⟩ h y
    have hn : ¬ (a = 0 ∧ b = 0) := by
      rintro ⟨rfl,rfl⟩
      exact h ⟨x,rfl⟩
    obtain ⟨c,hc⟩ := hs (x⁻¹ * y)
    obtain ⟨u,v,hu,hv⟩ := field_shift hn c
    refine ⟨(1,Multiplicative.ofAdd (u,v)),?_,?_⟩
    · change 1 * f (u*v) = 1
      rw [hu,hf,one_mul]
    · change 1 * x * f ((u+a)*(v+b)) = y
      rw [one_mul,hv,hc,mul_inv_cancel_left]

def start : Level := ⟨Unit,inferInstance,inferInstance,fun _ => Subsingleton.elim _ _⟩

def tower (n : ℕ) : Level := (fun A => (ext_exists A).choose)^[n] start

abbrev H (n : ℕ) := (tower n).G

lemma link_exists (n : ℕ) : Nonempty (Extension (tower n) (tower (n+1))) := by
  unfold tower
  rw [Function.iterate_succ_apply']
  exact (ext_exists _).choose_spec

def link (n : ℕ) := (link_exists n).some
def step (n : ℕ) : H n →* H (n+1) := (link n).emb
def back (n : ℕ) : H (n+1) → H n := (link n).r

end
end Retracts

namespace Retracts
noncomputable section

def up (i j : ℕ) (h : i ≤ j) : H i →* H j :=
  Nat.leRec (motive := fun k _ => H i →* H k) (MonoidHom.id _) (fun k _ f =>
    (step k).comp f) h

lemma up_id (i : ℕ) : up i i le_rfl = MonoidHom.id _ := Nat.leRec_self _ _

lemma up_succ {i j : ℕ} (h : i ≤ j) :
    up i (j+1) (Nat.le_succ_of_le h) = (step j).comp (up i j h) :=
  Nat.leRec_succ _ _ h

instance ds : DirectedSystem H (fun i j h => ⇑(up i j h)) where
  map_self := by intro i x; rw [up_id]; rfl
  map_map := by
    intro k j i hij hjk x
    induction k, hjk using Nat.le_induction with
    | base => rw [up_id]; rfl
    | succ k hk ih =>
      rw [up_succ hk, up_succ (le_trans hij hk)]
      simp only [MonoidHom.comp_apply, ih]

abbrev G := DirectLimit H up

def inc (i : ℕ) : H i →* G where
  toFun x := ⟦⟨i,x⟩⟧
  map_one' := (DirectLimit.one_def _).symm
  map_mul' x y := (DirectLimit.mul_def i x y).symm

lemma inc_up (i j : ℕ) (h : i ≤ j) (x : H i) :
    inc j (up i j h x) = inc i x :=
  DirectLimit.mk_apply (f := up) i j x h

lemma inc_step (i : ℕ) (x : H i) :
    inc (i+1) (step i x) = inc i x := by
  have h := inc_up i (i+1) (Nat.le_succ i) x
  rw [up_succ le_rfl, up_id] at h
  exact h

lemma reprG (z : G) : ∃ i x, z = inc i x :=
  DirectLimit.exists_eq_mk _ z

lemma later (z : G) (i : ℕ) : ∃ j ≥ i, ∃ x, z = inc j x := by
  obtain ⟨k,x,rfl⟩ := reprG z
  exact ⟨max i k, le_max_left _ _, _, (inc_up k _ (le_max_right i k) x).symm⟩

lemma inc_inj (i : ℕ) : Function.Injective (inc i) := by
  apply DirectLimit.mk_injective up _ i
  intro k j h
  induction j,h using Nat.le_induction with
  | base => rw [up_id]; exact Function.injective_id
  | succ j hj ih =>
    rw [up_succ hj]
    exact (Function.LeftInverse.injective (show Function.LeftInverse (back j) (step j)
      from (link j).retract)).comp ih

lemma boolean (z : G) : z * z = 1 := by
  obtain ⟨i,a,rfl⟩ := reprG z
  rw [← map_mul,(tower i).square a,map_one]

lemma count : Countable G := by
  apply Function.Surjective.countable (f := fun t : Σ i, H i => inc t.1 t.2)
  intro z
  obtain ⟨i,x,rfl⟩ := reprG z
  exact ⟨⟨i,x⟩,rfl⟩

lemma infinite : Infinite G := by
  have hs (i : ℕ) : ∃ z : H (i+1), z ∉ Set.range (step i) := (link i).strict
  choose z hz using hs
  let f (i : ℕ) := inc (i+1) (z i)
  have hn {i j : ℕ} (h : i < j) : f i ≠ f j := by
    intro he
    apply hz j
    exact ⟨up _ _ h (z i), inc_inj _ (by rw [inc_step,inc_up]; exact he)⟩
  apply Infinite.of_injective f
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => hn h he.symm) (le_of_not_gt fun h => hn h he)

/- The projection at level n is obtained by applying the retractions
down to n to any sufficiently late representative. -/
def down (i j : ℕ) (h : i ≤ j) : H j → H i :=
  Nat.leRec (motive := fun k _ => H k → H i) id (fun k _ f => f ∘ back k) h

lemma down_id (i : ℕ) : down i i le_rfl = id := Nat.leRec_self _ _

lemma down_succ {i j : ℕ} (h : i ≤ j) :
    down i (j+1) (Nat.le_succ_of_le h) = down i j h ∘ back j :=
  Nat.leRec_succ _ _ h

lemma down_up {i j k : ℕ} (h : i ≤ j) (l : j ≤ k) (x : H j) :
    down i k (h.trans l) (up j k l x) = down i j h x := by
  induction k,l using Nat.le_induction with
  | base => rw [up_id]; rfl
  | succ k hk ih =>
    rw [down_succ (h.trans hk),up_succ hk,Function.comp_apply,MonoidHom.comp_apply]
    exact (congrArg (down i k _) ((link k).retract _)).trans ih

lemma value_exists (i : ℕ) (z : G) :
    ∃ a : H i, ∀ j (h : i ≤ j) (x : H j), z = inc j x → down i j h x = a := by
  obtain ⟨k,hk,u,rfl⟩ := later z i
  refine ⟨down i k hk u,?_⟩
  intro j hj x he
  have hs : up j (max j k) (le_max_left _ _) x = up k (max j k) (le_max_right _ _) u :=
    inc_inj _ (by rw [inc_up,inc_up,he])
  rw [← down_up hj (le_max_left j k),hs,down_up]

def πG (i : ℕ) (z : G) : H i := (value_exists i z).choose

lemma at_level {i j : ℕ} (h : i ≤ j) (x : H j) :
    πG i (inc j x) = down i j h x := ((value_exists i (inc j x)).choose_spec j h x rfl).symm

lemma proj_inc (i : ℕ) (x : H i) : πG i (inc i x) = x := by
  rw [at_level le_rfl,down_id]; rfl

lemma proj_one (i : ℕ) : πG i 1 = 1 := by
  rw [← map_one (inc i),proj_inc]

end
end Retracts

namespace Retracts
noncomputable section
open OMA.S_mo_292652

lemma down_trans {i j k : ℕ} (h : i ≤ j) (l : j ≤ k) (x : H k) :
    down i k (h.trans l) x = down i j h (down j k l x) := by
  induction k,l using Nat.le_induction with
  | base => rw [down_id]; rfl
  | succ k hk ih =>
    rw [down_succ (h.trans hk),down_succ hk]
    exact ih (back k x)

lemma proj_down {i j : ℕ} (h : i ≤ j) (x : G) : πG i x = down i j h (πG j x) := by
  obtain ⟨k,hk,z,rfl⟩ := later x j
  rw [at_level (h.trans hk),at_level hk,down_trans h hk]

lemma proj_back (i : ℕ) (x : G) : πG i x = back i (πG (i+1) x) := by
  rw [proj_down (Nat.le_succ i),down_succ le_rfl,down_id]
  rfl

lemma lower {i j : ℕ} (h : i ≤ j) {x y : G} (he : πG j x = πG j y) :
    πG i x = πG i y := by
  rw [proj_down h,he,← proj_down h]

lemma down_mul {i j : ℕ} (h : i ≤ j) (u : H i) (x : H j) :
    down i j h (up i j h u * x) = u * down i j h x := by
  induction j,h using Nat.le_induction with
  | base => rw [up_id,down_id]; rfl
  | succ j hj ih =>
    rw [up_succ hj,MonoidHom.comp_apply,down_succ hj,Function.comp_apply,Function.comp_apply]
    have he : back j (step j (up i j hj u) * x) = up i j hj u * back j x :=
      (link j).action _ _
    rw [he,ih]

lemma proj_mul (i : ℕ) (u : H i) (x : G) :
    πG i (inc i u * x) = u * πG i x := by
  obtain ⟨j,hj,v,rfl⟩ := later x i
  rw [← inc_up i j hj,← map_mul,at_level hj,at_level hj,down_mul]

instance topo : TopologicalSpace G where
  IsOpen s := ∀ x ∈ s, ∃ i, ∀ y, πG i y = πG i x → y ∈ s
  isOpen_univ := fun _ _ => ⟨0,fun _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro s t hs ht x hx
    obtain ⟨i,hi⟩ := hs x hx.1
    obtain ⟨j,hj⟩ := ht x hx.2
    exact ⟨max i j,fun y h =>
      ⟨hi y (lower (le_max_left _ _) h),hj y (lower (le_max_right _ _) h)⟩⟩
  isOpen_sUnion := by
    intro s hs x hx
    obtain ⟨t,ht,hx⟩ := Set.mem_sUnion.mp hx
    obtain ⟨i,hi⟩ := hs t ht x hx
    exact ⟨i,fun y h => Set.mem_sUnion.mpr ⟨_,ht,hi _ h⟩⟩

lemma cylinder (x : G) (i : ℕ) : IsOpen {y | πG i y = πG i x} :=
  fun _ h => ⟨i,fun _ he => he.trans h⟩

lemma open_at {s : Set G} (hs : IsOpen s) {x : G} (hx : x ∈ s) :
    ∃ i, ∀ y, πG i y = πG i x → y ∈ s := hs x hx

lemma haus : T2Space G := by
  apply (t2Space_iff _).mpr
  intro x y h
  obtain ⟨i,u,rfl⟩ := reprG x
  obtain ⟨j,hj,v,rfl⟩ := later y i
  refine ⟨_,_,cylinder (inc i u) j,cylinder (inc j v) j,rfl,rfl,Set.disjoint_left.mpr ?_⟩
  intro z hx hy
  apply h
  rw [← inc_up i j hj]
  have he : πG j (inc i u) = πG j (inc j v) := Eq.trans (Eq.symm hx) hy
  rw [← inc_up i j hj,proj_inc,proj_inc] at he
  rw [he]

lemma translation (x : G) : Continuous (fun y => x * y) := by
  apply continuous_def.mpr
  intro s hs z hz
  obtain ⟨i,hi⟩ := open_at hs (show x * z ∈ s from hz)
  obtain ⟨j,hj,u,rfl⟩ := later x i
  refine ⟨j,fun y he => hi _ (lower hj ?_)⟩
  change πG j (inc j u * y) = πG j (inc j u * z)
  rw [proj_mul,proj_mul,he]

lemma semi : IsSemitopologicalGroup G :=
  ⟨haus,fun x => ⟨translation x,by simpa only [mul_comm x] using translation x⟩⟩

end
end Retracts

namespace Retracts
noncomputable section
open OMA.S_mo_292652 Filter Topology

variable {Y : Type} [Group Y] [TopologicalSpace Y] (sy : IsSemitopologicalGroup Y)
  (f : G →* Y) (fi : Function.Injective f) (fc : Continuous f)

lemma tend_shift {l : Filter G} {x : G} (hf : Tendsto f l (𝓝 (f x))) (t : G)
    (ht : Continuous (fun y => f t * y)) :
    Tendsto (fun z => f (t * z)) l (𝓝 (f (t*x))) := by
  simpa only [map_mul, Function.comp_def] using (ht.tendsto (f x)).comp hf

include sy fi fc

lemma no_new {l : Filter G} (hf : Tendsto f l (𝓝 (f 1))) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ᶠ z in l, πG (n+1) z = step n (πG n z) := by
  let _ := sy.1
  let _ := infinite
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  obtain ⟨U,V,hU,hV,h1,h2,hd⟩ := t2_separation (fi.ne hg.symm)
  obtain ⟨i,hi⟩ := open_at (fc.isOpen_preimage U hU) (x := 1) h1
  obtain ⟨j,hj⟩ := open_at (fc.isOpen_preimage V hV) (x := g) h2
  refine ⟨max i j,?_⟩
  intro n hn
  have hh : ∀ᶠ z in l, ∀ t : H (n+1),
      back n t = 1 → f (inc (n+1) t * z) ∈ U := by
    rw [eventually_all]
    intro t
    by_cases ht : back n t = 1
    · have hmem : f (inc (n+1) t * 1) ∈ U := by
        rw [mul_one]
        apply hi
        apply lower ((le_max_left i j).trans hn)
        rw [proj_one,proj_back n (inc _ _),proj_inc,ht]
      exact ((tend_shift f hf (inc _ t) (sy.2 _).1).eventually
        (hU.mem_nhds hmem)).mono (fun _ h _ => h)
    · exact Eventually.of_forall fun _ h => (ht h).elim
  filter_upwards [hh] with z hz
  by_cases he : πG (n+1) z ∈ Set.range (step n)
  · obtain ⟨a,ha⟩ := he
    rw [proj_back n z,← ha]
    exact congrArg (step n) ((link n).retract a).symm
  · obtain ⟨t,ht,htz⟩ := (link n).shift (πG (n+1) z) he (πG n g)
    exfalso
    apply Set.disjoint_left.mp hd (hz t ht)
    apply hj
    apply lower ((le_max_right i j).trans hn)
    rw [proj_back n (inc _ _ * z),proj_mul]
    exact htz

lemma level_limit {l : Filter G} (hf : Tendsto f l (𝓝 (f 1))) (i : ℕ) :
    ∀ᶠ z in l, πG i z = 1 := by
  let _ := sy.1
  obtain ⟨N,hN⟩ := no_new sy f fi fc hf
  let j := max N i
  have hj : N ≤ j := le_max_left _ _
  have he (k : ℕ) (hk : j ≤ k) :
      ∀ᶠ z in l, πG k z = up j k hk (πG j z) := by
    induction k,hk using Nat.le_induction with
    | base => rw [up_id]; exact Eventually.of_forall fun _ => rfl
    | succ k hk ih =>
      filter_upwards [ih,hN k (hj.trans hk)] with z hz hw
      rw [hw,hz,up_succ hk,MonoidHom.comp_apply]
  have hh : ∀ᶠ z in l, ∀ a : H j, πG j z = a → a = 1 := by
    rw [eventually_all]
    intro a
    by_cases ha : a = 1
    · exact Eventually.of_forall fun _ _ => ha
    have hn : (1 : G) ≠ inc j a := by
      intro h
      exact ha (inc_inj j (h.symm.trans (map_one _).symm))
    obtain ⟨U,V,hU,hV,h1,h2,hd⟩ := t2_separation (fi.ne hn)
    obtain ⟨m,hm⟩ := open_at (fc.isOpen_preimage V hV) (x := inc j a) h2
    filter_upwards [he (max j m) (le_max_left _ _),hf.eventually (hU.mem_nhds h1)]
      with z hz hu h
    exfalso
    apply Set.disjoint_left.mp hd hu
    apply hm
    apply lower (le_max_right j m)
    rw [hz,h,← inc_up j (max j m) (le_max_left _ _) a,proj_inc]
  filter_upwards [hh] with z hz
  exact (lower (show i ≤ j from le_max_right _ _) ((hz _ rfl).trans
    (proj_one j).symm)).trans (proj_one i)

lemma reflect {l : Filter G} {x : G} (hf : Tendsto f l (𝓝 (f x))) {s : Set G}
    (hs : IsOpen s) (hx : x ∈ s) : ∀ᶠ z in l, z ∈ s := by
  obtain ⟨i,hi⟩ := open_at hs hx
  obtain ⟨j,hj,u,rfl⟩ := later x i
  have ht : Tendsto f (map (fun z => inc j u * z) l) (𝓝 (f 1)) := by
    rw [tendsto_map'_iff]
    have ht := tend_shift f hf (inc j u) (sy.2 _).1
    rw [boolean] at ht
    exact ht
  have he : ∀ᶠ z in l, πG j (inc j u * z) = 1 :=
    eventually_map.mp (level_limit sy f fi fc ht j)
  filter_upwards [he] with z hz
  apply hi
  apply lower hj
  rw [proj_mul] at hz
  rw [proj_inc]
  exact mul_left_cancel (hz.trans ((tower j).square u).symm)

lemma opened (fs : Function.Surjective f) : IsOpenMap f := by
  intro s hs
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have he := reflect sy f fi fc (l := comap f (𝓝 (f x))) tendsto_comap hs hx
  filter_upwards [eventually_comap.mp he] with y hy
  obtain ⟨z,rfl⟩ := fs y
  exact ⟨z,hy z rfl,rfl⟩

end
end Retracts

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292652.main) := by
  intro h
  apply h Retracts.G Retracts.count Retracts.infinite Retracts.boolean Retracts.semi
  intro Y _ _ sy f hf fc
  exact Retracts.opened sy f hf.1 fc hf.2
