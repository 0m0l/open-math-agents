import OMAStatements.S_mo_57958
open OMA.S_mo_57958
open Filter Set
open scoped Topology
namespace Verdier

/-- Godement type: sections are determined by, and freely built from, their values under `ev`. -/
def Godement {k Y : Type} [Field k] [TopologicalSpace Y] (I : SheafComplex k Y) : Prop :=
  ∀ i, ∃ (M : Y → ModuleCat.{0} k) (ev : ∀ y, I.V i y →ₗ[k] M y),
    (∀ m : ∀ y, M y, ∃ s, (∀ y, s ∈ I.localSections i y) ∧ ∀ y, ev y (s y) = m y) ∧
    (∀ y s, s ∈ I.localSections i y → (∀ᶠ z in 𝓝 y, ev z (s z) = 0) → s y = 0)

namespace Res

theorem exists_ext {Y Z : Type} {M : Y → Type} [∀ y, Zero (M y)] (c : Z → Y) (B : Set Z)
    (h : InjOn c B) (g : ∀ z, M (c z)) : ∃ m : ∀ y, M y, ∀ z ∈ B, m (c z) = g z := by
  have key : ∀ y, ∃ v : M y, ∀ z ∈ B, ∀ e : c z = y, v = e ▸ g z := by
    intro y
    by_cases hy : ∃ z ∈ B, c z = y
    · obtain ⟨z, hz, rfl⟩ := hy
      refine ⟨g z, fun z' hz' e => ?_⟩
      obtain rfl := h hz' hz e
      rfl
    · exact ⟨0, fun z hz e => absurd ⟨z, hz, e⟩ hy⟩
  choose m hm using key
  exact ⟨m, fun z hz => hm (c z) z hz rfl⟩

end Res

theorem godement_flabbyAlong {k Y Z : Type} [Field k] [TopologicalSpace Y] [TopologicalSpace Z]
    {I : SheafComplex k Y} (hI : Godement I) (c : Z → Y) (A : Set Z)
    (hinj : ∀ z ∈ A, ∃ N ∈ 𝓝 z, InjOn c (A ∩ N))
    (hcont : ∀ z ∈ A, Tendsto c (𝓝[A] z) (𝓝 (c z)))
    (hopen : ∀ z ∈ A, 𝓝 (c z) ≤ map c (𝓝[A] z)) : FlabbyAlong I c A := by
  classical
  intro i U hU s hs
  obtain ⟨M, ev, hglob, huniq⟩ := hI i
  let g : ∀ z, M (c z) := fun z => if z ∈ U then ev (c z) (s z) else 0
  have key : ∀ z, ∃ (S : ∀ y, I.V i y) (N : Set Z), (∀ y, S ∈ I.localSections i y) ∧
      (z ∈ A → N ∈ 𝓝 z ∧ ∀ z' ∈ A ∩ N, ev (c z') (S (c z')) = g z') := by
    intro z
    by_cases hz : z ∈ A
    · obtain ⟨N, hN, hinjN⟩ := hinj z hz
      obtain ⟨m, hm⟩ := Res.exists_ext (M := fun y => M y) c (A ∩ N) hinjN g
      obtain ⟨S, hS, hSm⟩ := hglob m
      exact ⟨S, N, hS, fun _ => ⟨hN, fun z' hz' => (hSm _).trans (hm z' hz')⟩⟩
    · exact ⟨0, univ, fun y => Submodule.zero_mem _, fun h => absurd h hz⟩
  choose S N hS hSN using key
  have loc : ∀ z ∈ A, ∀ σ ∈ I.localSections i (c z),
      (∀ᶠ z' in 𝓝[A] z, ev (c z') (σ (c z')) = g z') → S z (c z) = σ (c z) := by
    intro z hz σ hσ h
    have h1 : (S z - σ) ∈ I.localSections i (c z) := Submodule.sub_mem _ (hS z _) hσ
    have h2 : ∀ᶠ z' in 𝓝[A] z, ev (c z') ((S z - σ) (c z')) = 0 := by
      obtain ⟨hN, hN'⟩ := hSN z hz
      filter_upwards [h, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with z' h1 h2 h3
      show ev (c z') (S z (c z') - σ (c z')) = 0
      rw [map_sub, hN' z' ⟨h2, h3⟩, h1, sub_self]
    exact sub_eq_zero.1 (huniq (c z) _ h1 (hopen z hz (eventually_map.2 h2)))
  refine ⟨fun z => S z (c z), fun z hz => ⟨S z, hS z _, ?_⟩, fun z hz => ?_⟩
  · obtain ⟨hN, hN'⟩ := hSN z hz
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_mem_nhds_iff.2 hN)]
      with z1 h1 h2
    refine loc z1 h1 (S z) (hS z _) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with z2 h3 h4
    exact hN' z2 ⟨h3, h4⟩
  · obtain ⟨σ, hσ, hσs⟩ := hs z hz
    have hnh : 𝓝[A ∩ U] z = 𝓝[A] z := by
      rw [inter_comm]; exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz.2))
    have h0 : s z = σ (c z) := hσs.self_of_nhdsWithin hz
    refine (loc z hz.1 σ hσ ?_).trans h0.symm
    rw [hnh] at hσs
    filter_upwards [hσs, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz.2)] with z' h1 h2
    show _ = if z' ∈ U then ev (c z') (s z') else 0
    rw [if_pos h2, h1]

namespace Res


theorem ind (b : ℤ) {P : ℤ → Prop} (h0 : ∀ i < b, P i) (h1 : ∀ i, P (i-1) → P i) (i : ℤ) :
    P i := by
  have key : ∀ n : ℕ, ∀ i : ℤ, i < b + n → P i := by
    intro n
    induction n with
    | zero => intro i hi; exact h0 i (by simpa using hi)
    | succ n ih => intro i hi; exact h1 i (ih (i-1) (by push_cast at hi; omega))
  exact key (i - b + 1).toNat i (by omega)

variable {k Y : Type} [Field k] [TopologicalSpace Y] (W : Y → ℤ → Type)
  [∀ y j, AddCommGroup (W y j)] [∀ y j, Module k (W y j)]

/-- Values at one more point, in all degrees. -/
abbrev Fam := ∀ (y : Y) (j : ℤ), W y j

/-- Representatives of all stalks of the resolution. -/
abbrev Rep := List Y → Fam W

variable {W}

/-- The representative `s` vanishes in the stalk at `x` in degree `i`. -/
inductive Null (b : ℤ) : ℤ → Y → Rep W → Prop
  | base {i x s} : i < b → Null b i x s
  | step {i x s} (S : Set Y) (hS : S ∈ 𝓝 x) (h0 : ∀ z ∈ S, s [] z i = 0)
      (h1 : ∀ z ∈ S, Null b (i-1) z (fun l => s (z :: l))) : Null b i x s

variable {b : ℤ} (hb : ∀ i < b, ∀ y, Subsingleton (W y i))
include hb

theorem null_iff {i : ℤ} {x : Y} {s : Rep W} : Null b i x s ↔
    ∀ᶠ z in 𝓝 x, s [] z i = 0 ∧ Null b (i-1) z (fun l => s (z :: l)) := by
  constructor
  · rintro (hi | ⟨S, hS, h0, h1⟩)
    · exact Eventually.of_forall fun z =>
        ⟨(hb i hi z).elim _ _, Null.base (by omega)⟩
    · filter_upwards [hS] with z hz using ⟨h0 z hz, h1 z hz⟩
  · intro h
    exact Null.step _ h (fun z hz => hz.1) (fun z hz => hz.2)

theorem null_zero (i : ℤ) : ∀ x : Y, Null b i x (0 : Rep W) := by
  induction i using ind b with
  | h0 i hi => exact fun x => Null.base hi
  | h1 i ih => exact fun x => (null_iff hb).2 (Eventually.of_forall fun z => ⟨rfl, ih z⟩)

theorem null_add (i : ℤ) : ∀ (x : Y) (s t : Rep W), Null b i x s → Null b i x t →
    Null b i x (s + t) := by
  induction i using ind b with
  | h0 i hi => exact fun x s t _ _ => Null.base hi
  | h1 i ih =>
    intro x s t hs ht
    rw [null_iff hb] at hs ht ⊢
    filter_upwards [hs, ht] with z h1 h2
    refine ⟨?_, ih z _ _ h1.2 h2.2⟩
    show s [] z i + t [] z i = 0
    rw [h1.1, h2.1, add_zero]

theorem null_smul (i : ℤ) : ∀ (x : Y) (c : k) (s : Rep W), Null b i x s → Null b i x (c • s) := by
  induction i using ind b with
  | h0 i hi => exact fun x c s _ => Null.base hi
  | h1 i ih =>
    intro x c s hs
    rw [null_iff hb] at hs ⊢
    filter_upwards [hs] with z h1
    refine ⟨?_, ih z _ _ h1.2⟩
    show c • s [] z i = 0
    rw [h1.1, smul_zero]

variable (k) in
/-- The stalk at `x` in degree `i` is the quotient by this submodule. -/
def N (i : ℤ) (x : Y) : Submodule k (Rep W) where
  carrier := {s | Null b i x s}
  zero_mem' := null_zero hb i x
  add_mem' := fun hs ht => null_add hb i x _ _ hs ht
  smul_mem' := fun c _ hs => null_smul hb i x c _ hs

variable (k) in
/-- Vanishing of the value at `x`. -/
def Q (i : ℤ) (x : Y) : Submodule k (Rep W) where
  carrier := {s | s [] x i = 0 ∧ (fun l => s (x :: l)) ∈ N k hb (i-1) x}
  zero_mem' := ⟨rfl, Submodule.zero_mem _⟩
  add_mem' := by
    intro s t hs ht
    refine ⟨?_, Submodule.add_mem _ hs.2 ht.2⟩
    show s [] x i + t [] x i = 0
    rw [hs.1, ht.1, add_zero]
  smul_mem' := by
    intro c s hs
    refine ⟨?_, Submodule.smul_mem _ c hs.2⟩
    show c • s [] x i = 0
    rw [hs.1, smul_zero]

theorem mem_N {i : ℤ} {x : Y} {s : Rep W} :
    s ∈ N k hb i x ↔ ∀ᶠ z in 𝓝 x, s ∈ Q k hb i z := null_iff hb

theorem N_near {i : ℤ} {x : Y} {s : Rep W} (h : s ∈ N k hb i x) :
    ∀ᶠ z in 𝓝 x, s ∈ N k hb i z := by
  rw [mem_N hb] at h
  filter_upwards [eventually_eventually_nhds.2 h] with z hz
  exact (mem_N hb).2 hz

theorem N_le_Q {i : ℤ} {x : Y} {s : Rep W} (h : s ∈ N k hb i x) : s ∈ Q k hb i x :=
  ((mem_N hb).1 h).self_of_nhds

omit hb in
variable (k W) in
/-- Drop the first point. -/
def shift (z : Y) : Rep W →ₗ[k] Rep W := LinearMap.funLeft k (Fam W) (fun l => z :: l)

omit hb in
variable (k W) in
/-- Families of values as representatives. -/
def emb : Fam W →ₗ[k] Rep W := LinearMap.pi fun l => match l with
  | [] => LinearMap.id
  | _ :: _ => 0

theorem emb_mem {i : ℤ} {x : Y} {f : Fam W} :
    emb k W f ∈ N k hb i x ↔ ∀ᶠ z in 𝓝 x, f z i = 0 := by
  rw [mem_N hb]
  refine eventually_congr (Eventually.of_forall fun z => ?_)
  exact ⟨fun h => h.1, fun h => ⟨h, Submodule.zero_mem _⟩⟩

theorem mem_N_succ {i : ℤ} {x : Y} {s : Rep W} :
    s ∈ N k hb (i+1) x ↔ ∀ᶠ z in 𝓝 x, s [] z (i+1) = 0 ∧ shift k W z s ∈ N k hb i z := by
  have h := mem_N (k := k) hb (i := i+1) (x := x) (s := s)
  refine h.trans (eventually_congr (Eventually.of_forall fun z => ?_))
  have h' : (s ∈ Q k hb (i+1) z) ↔
      (s [] z (i+1) = 0 ∧ shift k W z s ∈ N k hb (i+1-1) z) := Iff.rfl
  rw [h', add_sub_cancel_right]

omit hb in
theorem ind' (b : ℤ) {P : ℤ → Prop} (h0 : ∀ i < b, P i) (h1 : ∀ i, P i → P (i+1)) (i : ℤ) :
    P i :=
  ind b h0 (fun i h => by have := h1 (i-1) h; rwa [sub_add_cancel] at this) i

omit hb in
variable (k W) in
/-- What the resolution needs from the pulled back complex: canonical linear extensions
`hat y j v` of a stalk element `v` at `y`, and the differential on all degrees together. -/
structure Dat where
  δ : ∀ y j, W y j →ₗ[k] W y (j+1)
  δδ : ∀ y j v, δ y (j+1) (δ y j v) = 0
  D : ∀ y, (∀ j, W y j) →ₗ[k] ∀ j, W y j
  hD : ∀ y v j, D y v (j+1) = δ y j (v j)
  hat : ∀ y j, W y j →ₗ[k] ∀ z, W z j
  hat_self : ∀ y j v, hat y j v y = v
  hat_near : ∀ y j v, ∀ᶠ z in 𝓝 y, ∀ᶠ w in 𝓝 z, hat y j v w = hat z j (hat y j v z) w
  hat_d : ∀ y j v, ∀ᶠ z in 𝓝 y, δ z j (hat y j v z) = hat y (j+1) (δ y j v) z

variable (T : Dat k W)

omit hb in
/-- Canonical extension in all degrees. -/
def H (y : Y) : (∀ j, W y j) →ₗ[k] Fam W :=
  LinearMap.pi fun z => LinearMap.pi fun j =>
    (LinearMap.proj z).comp ((T.hat y j).comp (LinearMap.proj j))

omit hb in
theorem H_apply (y : Y) (v : ∀ j, W y j) (z : Y) (j : ℤ) : H T y v z j = T.hat y j (v j) z := rfl

omit hb in
variable (k W) in
def val (l : List Y) : Rep W →ₗ[k] Fam W := LinearMap.proj (φ := fun _ : List Y => Fam W) l

omit hb in
variable (k W) in
def val0 (z : Y) : Rep W →ₗ[k] ∀ j, W z j :=
  (LinearMap.proj (φ := fun z : Y => ∀ j, W z j) z).comp (val k W [])

omit hb in
def dL : List Y → (Rep W →ₗ[k] Fam W)
  | [] => LinearMap.pi fun y => (T.D y).comp (val0 k W y)
  | z :: l => val k W l - (val k W l).comp ((emb k W).comp ((H T z).comp (val0 k W z)))
      - (dL l).comp (shift k W z)

omit hb in
/-- The differential on representatives. -/
def dE : Rep W →ₗ[k] Rep W := LinearMap.pi (dL T)

omit hb in
theorem dE_nil (s : Rep W) (y : Y) : dE T s [] y = T.D y (s [] y) := rfl

omit hb in
theorem shift_dE (s : Rep W) (z : Y) : shift k W z (dE T s) =
    s - emb k W (H T z (s [] z)) - dE T (shift k W z s) := rfl

omit hb in
theorem shift_emb (f : Fam W) (z : Y) : shift k W z (emb k W f) = 0 := rfl

omit hb in
theorem emb_nil (f : Fam W) : emb k W f [] = f := rfl

theorem dE_mem (i : ℤ) : ∀ (x : Y) (s : Rep W), s ∈ N k hb i x → dE T s ∈ N k hb (i+1) x := by
  induction i using ind' (b-1) with
  | h0 i hi => exact fun x s _ => Null.base (by omega)
  | h1 i ih =>
    intro x s hs
    rw [mem_N_succ hb]
    filter_upwards [(mem_N_succ hb).1 hs, N_near hb hs] with z h1 h2
    constructor
    · rw [dE_nil, T.hD, h1.1, map_zero]
    · rw [shift_dE]
      refine Submodule.sub_mem _ (Submodule.sub_mem _ h2 ?_) (ih z _ h1.2)
      refine (emb_mem hb).2 (Eventually.of_forall fun w => ?_)
      rw [H_apply, h1.1, map_zero]
      rfl

theorem dE_emb (i : ℤ) (x : Y) (v : ∀ j, W x j) :
    dE T (emb k W (H T x v)) - emb k W (H T x (T.D x v)) ∈ N k hb (i+1) x := by
  rw [mem_N_succ hb]
  filter_upwards [T.hat_d x i (v i), T.hat_near x i (v i)] with z h1 h2
  constructor
  · show T.D z (H T x v z) (i+1) - H T x (T.D x v) z (i+1) = 0
    rw [T.hD, H_apply, H_apply, T.hD, h1, sub_self]
  · rw [map_sub, shift_dE, shift_emb, shift_emb, map_zero, sub_zero, sub_zero, emb_nil, ← map_sub]
    refine (emb_mem hb).2 (h2.mono fun w hw => ?_)
    show H T x v w i - H T z (H T x v z) w i = 0
    rw [H_apply, H_apply, H_apply, hw, sub_self]

theorem dE_dE (i : ℤ) : ∀ (x : Y) (s : Rep W), dE T (dE T s) ∈ N k hb (i+1+1) x := by
  induction i using ind' (b-2) with
  | h0 i hi => exact fun x s => Null.base (by omega)
  | h1 i ih =>
    intro x s
    rw [mem_N_succ hb]
    refine Eventually.of_forall fun z => ⟨?_, ?_⟩
    · rw [dE_nil, dE_nil, T.hD, T.hD, T.δδ]
    · have h : shift k W z (dE T (dE T s)) =
          (dE T (emb k W (H T z (s [] z))) - emb k W (H T z (T.D z (s [] z))))
            + dE T (dE T (shift k W z s)) := by
        rw [shift_dE, shift_dE, dE_nil, map_sub, map_sub]
        abel
      rw [h]
      exact Submodule.add_mem _ (dE_emb hb T (i+1) z _) (ih z _)

/-- The resolution as a complex of sheaves. -/
def cx : SheafComplex k Y where
  V i x := ModuleCat.of k (Rep W ⧸ N k hb i x)
  d i x := (N k hb i x).mapQ (N k hb (i+1) x) (dE T) (fun s hs => dE_mem hb T i x s hs)
  dd i x v := by
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact (Submodule.Quotient.mk_eq_zero _).2 (dE_dE hb T i x s)
  boundedBelow := ⟨b, fun i hi x => by
    have h : ∀ v : Rep W ⧸ N k hb i x, v = 0 := fun v => by
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact (Submodule.Quotient.mk_eq_zero _).2 (Null.base hi)
    exact ⟨fun u v => (h u).trans (h v).symm⟩⟩
  localSections i x :=
    { carrier := {σ | ∃ s : Rep W, ∀ᶠ y in 𝓝 x, σ y = (Submodule.Quotient.mk s : Rep W ⧸ N k hb i y)}
      zero_mem' := ⟨0, Eventually.of_forall fun _ => rfl⟩
      add_mem' := by
        rintro σ τ ⟨s, hs⟩ ⟨t, ht⟩
        refine ⟨s + t, ?_⟩
        filter_upwards [hs, ht] with y h1 h2
        show σ y + τ y = _
        rw [h1, h2]
        rfl
      smul_mem' := by
        rintro c σ ⟨s, hs⟩
        refine ⟨c • s, ?_⟩
        filter_upwards [hs] with y h1
        show c • σ y = _
        rw [h1]
        rfl }
  localAt := by
    rintro i x σ τ h ⟨s, hs⟩
    exact ⟨s, by filter_upwards [h, hs] with y h1 h2 using h1.symm.trans h2⟩
  nearby := by
    rintro i x σ ⟨s, hs⟩
    exact (eventually_eventually_nhds.2 hs).mono fun y hy => ⟨s, hy⟩
  realize := by
    intro i x v
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact ⟨fun y => (Submodule.Quotient.mk s : Rep W ⧸ N k hb i y),
      ⟨s, Eventually.of_forall fun _ => rfl⟩, rfl⟩
  uniqueGerm := by
    rintro i x σ ⟨s, hs⟩ h0
    have h1 : s ∈ N k hb i x :=
      (Submodule.Quotient.mk_eq_zero _).1 (hs.self_of_nhds.symm.trans h0)
    filter_upwards [hs, N_near hb h1] with y h2 h3
    exact h2.trans ((Submodule.Quotient.mk_eq_zero _).2 h3)
  differential := by
    rintro i x σ ⟨s, hs⟩
    refine ⟨dE T s, hs.mono fun y hy => ?_⟩
    show (N k hb i y).mapQ (N k hb (i+1) y) (dE T) _ (σ y) = _
    rw [hy]
    rfl

theorem cx_godement : Godement (cx hb T) := by
  intro i
  refine ⟨fun y => ModuleCat.of k (Rep W ⧸ Q k hb i y),
    fun y => (N k hb i y).mapQ (Q k hb i y) LinearMap.id (fun s hs => N_le_Q hb hs), ?_, ?_⟩
  · intro m
    choose r hr using fun y => Submodule.Quotient.mk_surjective (Q k hb i y) (m y)
    let S : Rep W := fun l => match l with
      | [] => fun w => r w [] w
      | z :: l => r z (z :: l)
    refine ⟨fun y => (Submodule.Quotient.mk S : Rep W ⧸ N k hb i y),
      fun y => ⟨S, Eventually.of_forall fun _ => rfl⟩, fun y => ?_⟩
    refine Eq.trans ?_ (hr y)
    refine (Submodule.Quotient.eq (Q k hb i y)).2 ⟨sub_self _, ?_⟩
    have h : (fun l => (S - r y) (y :: l)) = 0 := by
      funext l
      exact sub_self _
    show (fun l => (S - r y) (y :: l)) ∈ N k hb (i-1) y
    rw [h]
    exact Submodule.zero_mem _
  · rintro y σ ⟨s, hs⟩ h
    refine hs.self_of_nhds.trans ((Submodule.Quotient.mk_eq_zero _).2 ((mem_N hb).2 ?_))
    filter_upwards [hs, h] with z h1 h2
    rw [h1] at h2
    exact (Submodule.Quotient.mk_eq_zero _).1 h2

omit hb in
/-- One differential on all degrees together. -/
theorem exists_total {V : ℤ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    (δ : ∀ j, V j →ₗ[k] V (j+1)) :
    ∃ D : (∀ j, V j) →ₗ[k] ∀ j, V j, ∀ v j, D v (j+1) = δ j (v j) := by
  have key : ∀ j, ∃ E : (∀ j, V j) →ₗ[k] V j, ∀ i (h : i + 1 = j) (v : ∀ j, V j),
      E v = h ▸ δ i (v i) := by
    intro j
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
    refine ⟨(δ i).comp (LinearMap.proj i), fun i' h v => ?_⟩
    obtain rfl : i' = i := by omega
    rfl
  choose E hE using key
  exact ⟨LinearMap.pi E, fun v j => hE (j+1) j rfl v⟩

end Res

namespace Res

theorem exists_dat {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
    (F : SheafComplex k X) (p : Y → X) (hp : Continuous p) :
    ∃ T : Dat k (fun (y : Y) (j : ℤ) => (F.V j (p y) : Type)),
      (∀ y j v, T.δ y j v = F.d j (p y) v) ∧
      ∀ y j s, s ∈ F.localSections j (p y) → ∀ᶠ z in 𝓝 y, T.hat y j (s (p y)) z = s (p z) := by
  have h1 : ∀ (x : X) (j : ℤ), ∃ g : F.V j x →ₗ[k] ∀ x', F.V j x',
      ∀ v, g v ∈ F.localSections j x ∧ g v x = v := by
    intro x j
    let e : F.localSections j x →ₗ[k] F.V j x :=
      (LinearMap.proj (φ := fun x' => F.V j x') x).comp (F.localSections j x).subtype
    have he : LinearMap.range e = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro v
      obtain ⟨s, hs, hv⟩ := F.realize j x v
      exact ⟨⟨s, hs⟩, hv⟩
    obtain ⟨g, hg⟩ := e.exists_rightInverse_of_surjective he
    exact ⟨(F.localSections j x).subtype.comp g, fun v => ⟨(g v).2, LinearMap.congr_fun hg v⟩⟩
  choose g hg hgx using h1
  have h2 : ∀ (x : X) (j : ℤ) (s t : ∀ x', F.V j x'), s ∈ F.localSections j x →
      t ∈ F.localSections j x → s x = t x → ∀ᶠ x' in 𝓝 x, s x' = t x' := by
    intro x j s t hs ht h
    have h3 := F.uniqueGerm j x (s - t) (Submodule.sub_mem _ hs ht) (sub_eq_zero.2 h)
    exact h3.mono fun x' hx' => sub_eq_zero.1 hx'
  have h3 : ∀ (x : X) (j : ℤ) (s : ∀ x', F.V j x'), s ∈ F.localSections j x →
      ∀ᶠ x' in 𝓝 x, g x j (s x) x' = s x' :=
    fun x j s hs => h2 x j _ _ (hg x j _) hs (hgx x j _)
  choose D hD using fun y : Y => exists_total (fun j => F.d j (p y))
  refine ⟨{
    δ := fun y j => F.d j (p y)
    δδ := fun y j v => F.dd j (p y) v
    D := D
    hD := hD
    hat := fun y j => LinearMap.pi fun z =>
      (LinearMap.proj (φ := fun x' => F.V j x') (p z)).comp (g (p y) j)
    hat_self := fun y j v => hgx (p y) j v
    hat_near := ?_
    hat_d := ?_ }, fun _ _ _ => rfl, ?_⟩
  · intro y j v
    refine (hp.tendsto y).eventually (F.nearby j (p y) _ (hg (p y) j v)) |>.mono fun z hz => ?_
    exact ((hp.tendsto z).eventually (h3 (p z) j _ hz)).mono fun w hw => hw.symm
  · intro y j v
    refine (hp.tendsto y).eventually (h2 (p y) (j+1) _ _
      (F.differential j (p y) _ (hg (p y) j v)) (hg (p y) (j+1) (F.d j (p y) v)) ?_)
    show F.d j (p y) (g (p y) j v (p y)) = _
    rw [hgx, hgx]
  · intro y j s hs
    exact (hp.tendsto y).eventually (h3 (p y) j s hs)

end Res

open Res in
theorem exists_resolution {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
    (F : SheafComplex k X) (p : Y → X) (hp : Continuous p) :
    ∃ (I : SheafComplex k Y) (_ : Resolution F p I), Godement I := by
  classical
  obtain ⟨b, hb0⟩ := F.boundedBelow
  obtain ⟨T, hTd, hTs⟩ := exists_dat F p hp
  have hb : ∀ i < b, ∀ y, Subsingleton (F.V i (p y)) := fun i hi y => hb0 i hi (p y)
  let W : Y → ℤ → Type := fun y j => F.V j (p y)
  let m : ∀ i y, F.V i (p y) →ₗ[k] (cx hb T).V i y := fun i y =>
    (N k hb i y).mkQ.comp ((emb k W).comp ((H T y).comp (LinearMap.single k (W y) i)))
  refine ⟨cx hb T, { map := m, sections := ?_, quasi := ?_, flabby := ?_ }, cx_godement hb T⟩
  · intro i y s hs
    refine ⟨emb k W (fun w => Pi.single (M := W w) i (s (p w))), ?_⟩
    have h1 := (hp.tendsto y).eventually (F.nearby i (p y) s hs)
    refine h1.mono fun z hz => (Submodule.Quotient.eq _).2 ?_
    show emb k W (H T z (Pi.single (M := W z) i (s (p z))))
      - emb k W (fun w => Pi.single (M := W w) i (s (p w))) ∈ N k hb i z
    rw [← map_sub]
    refine (emb_mem hb).2 ((hTs z i s hz).mono fun w hw => ?_)
    show T.hat z i (Pi.single (M := W z) i (s (p z)) i) w - Pi.single (M := W w) i (s (p w)) i = 0
    rw [Pi.single_eq_same, Pi.single_eq_same]
    exact sub_eq_zero.2 hw
  · intro y
    have hsingle : ∀ i (v : ∀ j, W y j) (c : W y i), v i = c →
        emb k W (H T y v) - emb k W (H T y (Pi.single (M := W y) i c)) ∈ N k hb i y := by
      intro i v c hc
      rw [← map_sub]
      refine (emb_mem hb).2 (Eventually.of_forall fun w => ?_)
      show T.hat y i (v i) w - T.hat y i (Pi.single (M := W y) i c i) w = 0
      rw [Pi.single_eq_same, hc, sub_self]
    have hchain : ∀ i (v : W y i),
        (cx hb T).d i y (m i y v) = m (i+1) y (F.d i (p y) v) := by
      intro i v
      refine (Submodule.Quotient.eq _).2 ?_
      have h1 := dE_emb hb T i y (Pi.single (M := W y) i v)
      have h2 := hsingle (i+1) (T.D y (Pi.single (M := W y) i v)) (F.d i (p y) v)
        (by rw [T.hD, Pi.single_eq_same, hTd])
      have h3 := Submodule.add_mem _ h1 h2
      rw [sub_add_sub_cancel] at h3
      exact h3
    have hinj : ∀ i (v : W y (i+1)) (t : (cx hb T).V i y),
        (cx hb T).d i y t = m (i+1) y v → ∃ w : W y i, F.d i (p y) w = v := by
      intro i v t h0
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (N k hb i y) t
      have h1 : dE T u - emb k W (H T y (Pi.single (M := W y) (i+1) v)) ∈ N k hb (i+1) y :=
        (Submodule.Quotient.eq _).1 h0
      have h3 : T.D y (u [] y) (i+1)
          - T.hat y (i+1) (Pi.single (M := W y) (i+1) v (i+1)) y = 0 := (N_le_Q hb h1).1
      rw [T.hD, Pi.single_eq_same, T.hat_self, hTd] at h3
      exact ⟨u [] y i, sub_eq_zero.1 h3⟩
    have hsurj : ∀ i (t : (cx hb T).V (i+1) y), (cx hb T).d (i+1) y t = 0 →
        ∃ v : W y (i+1), F.d (i+1) (p y) v = 0 ∧
          ∃ r : (cx hb T).V i y, (cx hb T).d i y r = t - m (i+1) y v := by
      intro i t h0
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (N k hb (i+1) y) t
      have h1 : dE T u ∈ N k hb (i+1+1) y := (Submodule.Quotient.mk_eq_zero _).1 h0
      have h2 := ((mem_N_succ hb).1 h1).self_of_nhds
      have h3 : F.d (i+1) (p y) (u [] y (i+1)) = 0 := by
        rw [← hTd, ← T.hD]
        exact h2.1
      refine ⟨u [] y (i+1), h3,
        (Submodule.Quotient.mk (shift k W y u) : Rep W ⧸ N k hb i y), ?_⟩
      refine (Submodule.Quotient.eq _).2 ?_
      have h4 := h2.2
      rw [shift_dE] at h4
      have h6 := Submodule.neg_mem _ (Submodule.add_mem _ h4
        (hsingle (i+1) (u [] y) (u [] y (i+1)) rfl))
      have h7 : -(u - emb k W (H T y (u [] y)) - dE T (shift k W y u)
          + (emb k W (H T y (u [] y))
            - emb k W (H T y (Pi.single (M := W y) (i+1) (u [] y (i+1))))))
          = dE T (shift k W y u)
            - (u - emb k W (H T y (Pi.single (M := W y) (i+1) (u [] y (i+1))))) := by abel
      rw [h7] at h6
      exact h6
    refine ⟨fun i s _ => ⟨trivial, fun h => Eventually.of_forall fun _ => ?_,
      Eventually.of_forall fun _ => hchain i (s ())⟩, fun i => ⟨fun s hs ht => ?_, fun t ht => ?_⟩⟩
    · exact (congrArg (m i y) (eventually_top.1 h ())).trans (map_zero (m i y))
    · obtain ⟨t, -, ht⟩ := ht
      obtain ⟨w, hw⟩ := hinj i (s ()) (t ()) (eventually_top.1 ht ())
      exact ⟨fun _ => w, trivial, Eventually.of_forall fun _ => hw⟩
    · obtain ⟨v, hv, r, hr⟩ := hsurj i (t ()) (eventually_top.1 ht.2 ())
      exact ⟨fun _ => v, ⟨trivial, Eventually.of_forall fun _ => hv⟩, fun _ => r, trivial,
        Eventually.of_forall fun _ => hr⟩
  · exact godement_flabbyAlong (cx_godement hb T) id univ (fun z _ => ⟨univ, univ_mem, injOn_id _⟩)
      (fun z _ => by rw [nhdsWithin_univ]; exact tendsto_id)
      (fun z _ => by rw [nhdsWithin_univ, map_id]; exact le_rfl)

section Transfer
variable {k X : Type} [Field k] [TopologicalSpace X] {r : ℂ → X → X} {I K : SheafComplex k X}
  {J : SheafComplex k (X × ℂ)}

theorem continuous_b : Continuous (b : X × ℂ → X × ℂ) :=
  continuous_fst.prodMk (Complex.continuous_exp.comp continuous_snd)

/-- Neighbourhoods of a fibre contain open ones. -/
theorem eventually_comap_nhds {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {g : Y → Z}
    (hg : Continuous g) {z : Z} {P : Y → Prop} (h : ∀ᶠ y in comap g (𝓝 z), P y) :
    ∀ᶠ y in comap g (𝓝 z), ∀ᶠ y' in 𝓝 y, P y' := by
  rw [eventually_comap] at h ⊢
  filter_upwards [eventually_eventually_nhds.2 h] with z' hz' y hy
  subst hy
  exact (hg.continuousAt.eventually hz').mono fun y' hy' => hy' y' rfl

/-- `sp` only depends on germs along the fibre, for arbitrary families. -/
theorem sp_zero (M : Specialization r I J K) {i : ℤ} {x : X} {s : ∀ p, J.V i p}
    (h : ∀ᶠ p in comap b (𝓝 (x, (0:ℂ))), s p = 0) : M.sp i x s = 0 := by
  have hv : (Push J b (x, 0)).valid i s :=
    (eventually_comap_nhds continuous_b h).mono fun p hp =>
      J.localAt i p 0 s (hp.mono fun y hy => hy.symm) (J.localSections i p).zero_mem
  exact eventually_top.1 (((M.quasi x).1 i s hv).2.1 h) ()

theorem sp_congr (M : Specialization r I J K) {i : ℤ} {x : X} {s t : ∀ p, J.V i p}
    (h : ∀ᶠ p in comap b (𝓝 (x, (0:ℂ))), s p = t p) : M.sp i x s = M.sp i x t := by
  rw [← sub_eq_zero, ← map_sub]
  exact sp_zero M (h.mono fun p hp => sub_eq_zero.2 hp)

theorem sp_d (M : Specialization r I J K) {i : ℤ} {x : X} {s : ∀ p, J.V i p}
    (hs : (Push J b (x, 0)).valid i s) :
    K.d i x (M.sp i x s) = M.sp (i+1) x (fun p => J.d i p (s p)) :=
  eventually_top.1 ((M.quasi x).1 i s hs).2.2 ()

theorem pull_d (M : Specialization r I J K) (i : ℤ) (p : X × ℂ) (u : I.V i (a r p)) :
    J.d i p (M.pull.map i p u) = M.pull.map (i+1) p (I.d i (a r p) u) :=
  eventually_top.1 ((M.pull.quasi p).1 i (fun _ => u) trivial).2.2 ()

/-- Pulling a section back along `p ↦ (a r p, z p)` gives a germ of a section of `J`. -/
theorem valid_pull (M : Specialization r I J K) (har : Continuous (a r)) {i : ℤ}
    {A : Set (X × ℂ)} {s : ∀ q : X × ℂ, I.V i q.1} (hs : On I Prod.fst A i s) {x : X}
    {z : X × ℂ → ℂ}
    (h : ∀ᶠ p in comap b (𝓝 (x, (0:ℂ))), (a r p, z p) ∈ A ∧ ContinuousAt z p) :
    (Push J b (x, 0)).valid i (fun p => M.pull.map i p (s (a r p, z p))) := by
  refine (eventually_comap_nhds continuous_b h).mono fun p hp => ?_
  have hp0 := hp.self_of_nhds
  obtain ⟨t, ht, hst⟩ := hs (a r p, z p) hp0.1
  have htend : Tendsto (fun p' => (a r p', z p')) (𝓝 p) (𝓝[A] (a r p, z p)) :=
    tendsto_nhdsWithin_iff.2 ⟨har.continuousAt.prodMk hp0.2, hp.mono fun y hy => hy.1⟩
  refine J.localAt i p _ _ ?_ (M.pull.sections i p t ht)
  exact (htend.eventually hst).mono fun p' hp' => congrArg (M.pull.map i p') hp'.symm

theorem continuous_a (hr : Continuous fun q : ℂ × X => r q.1 q.2) : Continuous (a r) :=
  hr.comp ((Complex.continuous_exp.comp continuous_snd).prodMk continuous_fst)

theorem eventually_a_mem (hr : Continuous fun q : ℂ × X => r q.1 q.2) {U : Set X} (hU : IsOpen U)
    {v : X} (hv : r 0 v ∈ U) : ∀ᶠ p in comap b (𝓝 (v, (0:ℂ))), a r p ∈ U := by
  have h : Tendsto (fun p : X × ℂ => r p.2 p.1) (𝓝 (v, 0)) (𝓝 (r 0 v)) :=
    (hr.comp (continuous_snd.prodMk continuous_fst)).tendsto (v, (0:ℂ))
  exact (h.eventually (hU.mem_nhds hv)).comap b

/-- The chain property of `Transfer`, for a set `A` over `X` and a lift `z` compatible with it. -/
theorem transfer_chain (M : Specialization r I J K) (hr : Continuous fun q : ℂ × X => r q.1 q.2)
    {A : Set (X × ℂ)} {z : X × ℂ → X × ℂ → ℂ}
    (h1 : ∀ q ∈ A, ∀ᶠ p in comap b (𝓝 (q.1, (0:ℂ))),
      (a r p, z q p) ∈ A ∧ ContinuousAt (z q) p)
    (h2 : ∀ q ∈ A, ∀ᶠ q' in 𝓝[A] q, ∀ᶠ p in comap b (𝓝 (q'.1, (0:ℂ))), z q' p = z q p)
    {x : X} (hx : r 0 x = x) :
    (Over I Prod.fst A x).Chain (Over K Prod.fst A x) (Transfer M z) := by
  have hr0 : Continuous (r 0) := hr.comp (continuous_const.prodMk continuous_id)
  have hnear : ∀ U : Set X, IsOpen U → x ∈ U →
      ∀ᶠ q in (Over K Prod.fst A x).L, q ∈ A ∩ Prod.fst ⁻¹' (r 0 ⁻¹' U) := by
    intro U hU hxU
    have h3 : ∀ᶠ q : X × ℂ in comap Prod.fst (𝓝 x), q ∈ Prod.fst ⁻¹' (r 0 ⁻¹' U) :=
      preimage_mem_comap (hr0.continuousAt.preimage_mem_nhds (by rw [hx]; exact hU.mem_nhds hxU))
    exact eventually_inf_principal.2 (h3.mono fun q hq hqA => ⟨hqA, hq⟩)
  rintro i s ⟨U, hUx, hUo, hsU⟩
  have key : ∀ q ∈ A ∩ Prod.fst ⁻¹' (r 0 ⁻¹' U),
      (Push J b (q.1, 0)).valid i (fun p => M.pull.map i p (s (a r p, z q p))) := by
    rintro q ⟨hqA, hqU⟩
    exact valid_pull M (continuous_a hr) hsU
      (((h1 q hqA).and (eventually_a_mem hr hUo hqU)).mono fun p hp =>
        ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩)
  refine ⟨⟨r 0 ⁻¹' U, hr0.continuousAt.preimage_mem_nhds (by rw [hx]; exact hUx),
    hUo.preimage hr0, ?_⟩, ?_, ?_⟩
  · intro q hq
    refine ⟨fun v' => M.sp i v' (fun p => M.pull.map i p (s (a r p, z q p))),
      M.sections i q.1 _ (key q hq), ?_⟩
    have h3 : ∀ᶠ q' in 𝓝[A ∩ Prod.fst ⁻¹' (r 0 ⁻¹' U)] q,
        ∀ᶠ p in comap b (𝓝 (q'.1, (0:ℂ))), z q' p = z q p :=
      (h2 q hq.1).filter_mono (nhdsWithin_mono _ inter_subset_left)
    have hc : ∀ p, ∀ u v : ℂ, u = v →
        M.pull.map i p (s (a r p, u)) = M.pull.map i p (s (a r p, v)) := by
      rintro p u _ rfl; rfl
    exact h3.mono fun q' hq' => sp_congr M (hq'.mono fun p hp => hc p _ _ hp)
  · intro h0
    have h3 := eventually_comap.1 (eventually_inf_principal.1 h0)
    obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 h3
    refine (hnear V hVo hxV).mono fun q hq => ?_
    refine sp_zero M (((h1 q hq.1).and (eventually_a_mem hr hVo hq.2)).mono fun p hp => ?_)
    have h4 : s (a r p, z q p) = 0 := hV hp.2 (a r p, z q p) rfl hp.1.1
    exact (congrArg (M.pull.map i p) h4).trans (map_zero _)
  · refine (hnear U hUo (mem_of_mem_nhds hUx)).mono fun q hq => ?_
    exact (sp_d M (key q hq)).trans
      (congrArg (M.sp (i+1) q.1) (funext fun p => pull_d M i p _))

end Transfer

section Logs
variable {X : Type} [TopologicalSpace X] {f : X → ℂ}

theorem exp_inj_small {u v : ℂ} (h : Complex.exp u = Complex.exp v) (huv : ‖u - v‖ < 3) :
    u = v := by
  have h1 : Complex.exp (u - v) = Complex.exp 0 := by
    rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero _), Complex.exp_zero]
  have h2 : |(u - v).im| < 3 := (Complex.abs_im_le_norm _).trans_lt huv
  have h3 := Real.pi_gt_three
  rw [abs_lt] at h2
  have := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith)
    (by simpa using Real.pi_pos) (by simpa using Real.pi_pos.le) h1
  exact sub_eq_zero.1 this

theorem eventually_fst {v : X} {P : X → Prop} (h : ∀ᶠ v' in 𝓝 v, P v') :
    ∀ᶠ p : X × ℂ in comap b (𝓝 (v, (0:ℂ))), P p.1 := by
  have h1 : Tendsto Prod.fst (𝓝 (v, (0:ℂ))) (𝓝 v) := continuous_fst.tendsto (v, (0:ℂ))
  have h2 := (h1.eventually h).comap b
  exact h2

omit [TopologicalSpace X] in
theorem cover_ne {q : X × ℂ} (hq : q ∈ Cover f) : f q.1 ≠ 0 := by
  rw [show f q.1 = Complex.exp q.2 from hq]; exact Complex.exp_ne_zero _

theorem log_small (hf : Continuous f) {v : X} (hv : f v ≠ 0) :
    ∀ᶠ v' in 𝓝 v, f v' ≠ 0 ∧ f v' / f v ∈ Complex.slitPlane ∧
      ‖Complex.log (f v' / f v)‖ < 1 := by
  have h1 : Tendsto (fun v' => f v' / f v) (𝓝 v) (𝓝 1) := by
    have := (hf.div_const (f v)).tendsto v
    rwa [div_self hv] at this
  have h2 : Tendsto (fun v' => ‖Complex.log (f v' / f v)‖) (𝓝 v) (𝓝 0) := by
    have := ((continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp h1).norm
    simpa using this
  exact (hf.continuousAt.eventually_ne hv).and
    ((h1.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)).and
      (h2.eventually (gt_mem_nhds one_pos)))

omit [TopologicalSpace X] in
theorem exp_liftLog {q p : X × ℂ} (hq : q ∈ Cover f) (hp : f p.1 ≠ 0) :
    Complex.exp (LiftLog f q p) = Complex.exp p.2 * f p.1 := by
  have hq0 := cover_ne hq
  rw [LiftLog, Complex.exp_add, Complex.exp_add, Complex.exp_log (div_ne_zero hp hq0),
    ← show f q.1 = Complex.exp q.2 from hq]
  field_simp

theorem liftLog_mem {r : ℂ → X → X} (hf : Continuous f) (hfr : ∀ t v, f (r t v) = t * f v)
    {q : X × ℂ} (hq : q ∈ Cover f) :
    ∀ᶠ p in comap b (𝓝 (q.1, (0:ℂ))),
      (a r p, LiftLog f q p) ∈ Cover f ∧ ContinuousAt (LiftLog f q) p := by
  refine (eventually_fst (log_small hf (cover_ne hq))).mono fun p hp => ⟨?_, ?_⟩
  · exact (hfr _ _).trans (exp_liftLog hq hp.1).symm
  · exact (continuousAt_const.add (((hf.comp continuous_fst).continuousAt.div_const _).clog
      hp.2.1)).add continuousAt_snd

theorem liftLog_eq (hf : Continuous f) {q : X × ℂ} (hq : q ∈ Cover f) :
    ∀ᶠ q' in 𝓝[Cover f] q, ∀ᶠ p in comap b (𝓝 (q'.1, (0:ℂ))),
      LiftLog f q' p = LiftLog f q p := by
  have e2 : ∀ᶠ q' in 𝓝 q, ∀ᶠ v in 𝓝 q'.1, f v ≠ 0 ∧ f v / f q.1 ∈ Complex.slitPlane ∧
      ‖Complex.log (f v / f q.1)‖ < 1 :=
    (continuous_fst.tendsto q).eventually (eventually_eventually_nhds.2 (log_small hf (cover_ne hq)))
  have e3 : ∀ᶠ q' in 𝓝 q, ‖q'.2 - q.2‖ < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds e2, mem_nhdsWithin_of_mem_nhds e3,
    self_mem_nhdsWithin] with q' h1 h2 h3
  refine (eventually_fst (h1.and (log_small hf (cover_ne h3)))).mono fun p hp => ?_
  obtain ⟨⟨hp0, -, hp1⟩, -, -, hp2⟩ := hp
  refine exp_inj_small ((exp_liftLog h3 hp0).trans (exp_liftLog hq hp0).symm) ?_
  calc ‖LiftLog f q' p - LiftLog f q p‖
      = ‖(q'.2 - q.2) + (Complex.log (f p.1 / f q'.1) - Complex.log (f p.1 / f q.1))‖ := by
        unfold LiftLog; congr 1; ring
    _ ≤ ‖q'.2 - q.2‖ + (‖Complex.log (f p.1 / f q'.1)‖ + ‖Complex.log (f p.1 / f q.1)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ < 3 := by linarith

end Logs

/-- The exponential cover is a local homeomorphism onto its image. -/
theorem flabby_cover {k X : Type} [Field k] [TopologicalSpace X] {I : SheafComplex k X}
    (hI : Godement I) {f : X → ℂ} (hf : Continuous f) : FlabbyAlong I Prod.fst (Cover f) := by
  refine godement_flabbyAlong hI Prod.fst (Cover f) ?_ ?_ ?_
  · intro z hz
    refine ⟨{q | ‖q.2 - z.2‖ < 1},
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp), ?_⟩
    rintro q ⟨hq, hq'⟩ q' ⟨hp, hp'⟩ hqq
    refine Prod.ext hqq (exp_inj_small ?_ ?_)
    · rw [← show f q.1 = _ from hq, ← show f q'.1 = _ from hp, hqq]
    · have h1 : ‖q.2 - z.2‖ < 1 := hq'
      have h2 : ‖q'.2 - z.2‖ < 1 := hp'
      calc ‖q.2 - q'.2‖ = ‖(q.2 - z.2) - (q'.2 - z.2)‖ := by congr 1; ring
        _ ≤ ‖q.2 - z.2‖ + ‖q'.2 - z.2‖ := norm_sub_le _ _
        _ < 3 := by linarith
  · intro z _
    exact continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · intro z hz
    have hz0 := cover_ne hz
    have ht : Tendsto (fun v => (v, z.2 + Complex.log (f v / f z.1))) (𝓝 z.1)
        (𝓝[Cover f] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : ContinuousAt (fun v => (v, z.2 + Complex.log (f v / f z.1))) z.1 :=
          continuousAt_id.prodMk (continuousAt_const.add ((hf.continuousAt.div_const _).clog
            (by rw [div_self hz0]; exact Complex.one_mem_slitPlane)))
        have h2 := h1.tendsto
        simpa [div_self hz0] using h2
      · refine (log_small hf hz0).mono fun v hv => ?_
        change f v = Complex.exp (z.2 + Complex.log (f v / f z.1))
        rw [Complex.exp_add, Complex.exp_log (div_ne_zero hv.1 hz0),
          ← show f z.1 = _ from hz]
        field_simp
    calc 𝓝 z.1 = map Prod.fst (map (fun v => (v, z.2 + Complex.log (f v / f z.1))) (𝓝 z.1)) := by
          rw [map_map]; exact map_id.symm
      _ ≤ map Prod.fst (𝓝[Cover f] z) := map_mono ht

/-- A quotient `A / N`, with the quotient map extended linearly to the ambient space and a
linear section. -/
theorem exists_quot {k W : Type} [Field k] [AddCommGroup W] [Module k W] (A N : Submodule k W) :
    ∃ (Q : ModuleCat.{0} k) (q : W →ₗ[k] Q) (σ : Q →ₗ[k] W),
      (∀ v, σ v ∈ A) ∧ (∀ v, q (σ v) = v) ∧ ∀ s ∈ A, (q s = 0 ↔ s ∈ N) := by
  obtain ⟨q, hq⟩ := LinearMap.exists_extend (p := A) (N.submoduleOf A).mkQ
  obtain ⟨σ, hσ⟩ := (N.submoduleOf A).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (Submodule.mkQ_surjective _))
  have hq' : ∀ s : A, q s = (N.submoduleOf A).mkQ s := fun s => LinearMap.congr_fun hq s
  refine ⟨ModuleCat.of k (A ⧸ N.submoduleOf A), q, A.subtype ∘ₗ σ, fun v => (σ v).2,
    fun v => (hq' (σ v)).trans (LinearMap.congr_fun hσ v), fun s hs => ?_⟩
  rw [show q s = (N.submoduleOf A).mkQ ⟨s, hs⟩ from hq' ⟨s, hs⟩, Submodule.mkQ_apply]
  exact (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl

section StalkPush
variable {k X Y Z : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Families that are sections near the filter `L`. -/
def valSub (J : SheafComplex k Y) (L : Filter Y) (i : ℤ) : Submodule k (∀ y, J.V i y) where
  carrier := {s | ∀ᶠ y in L, s ∈ J.localSections i y}
  zero_mem' := show ∀ᶠ y in L, _ from Eventually.of_forall fun y => (J.localSections i y).zero_mem
  add_mem' {s t} hs ht := by
    have hs' : ∀ᶠ y in L, s ∈ J.localSections i y := hs
    have ht' : ∀ᶠ y in L, t ∈ J.localSections i y := ht
    exact (hs'.and ht').mono fun y h => (J.localSections i y).add_mem h.1 h.2
  smul_mem' c s hs := by
    have hs' : ∀ᶠ y in L, s ∈ J.localSections i y := hs
    exact hs'.mono fun y h => (J.localSections i y).smul_mem c h

/-- Families that vanish near the filter `L`. -/
def nullSub (J : SheafComplex k Y) (L : Filter Y) (i : ℤ) : Submodule k (∀ y, J.V i y) where
  carrier := {s | ∀ᶠ y in L, s y = 0}
  zero_mem' := show ∀ᶠ y in L, _ from Eventually.of_forall fun y => rfl
  add_mem' {s t} hs ht := by
    have hs' : ∀ᶠ y in L, s y = 0 := hs
    have ht' : ∀ᶠ y in L, t y = 0 := ht
    exact (hs'.and ht').mono fun y h => by rw [Pi.add_apply, h.1, h.2, add_zero]
  smul_mem' c s hs := by
    have hs' : ∀ᶠ y in L, s y = 0 := hs
    exact hs'.mono fun y h => by rw [Pi.smul_apply, h, smul_zero]

theorem mem_valSub {J : SheafComplex k Y} {L : Filter Y} {i : ℤ} {s : ∀ y, J.V i y} :
    s ∈ valSub J L i ↔ ∀ᶠ y in L, s ∈ J.localSections i y := Iff.rfl

theorem mem_nullSub {J : SheafComplex k Y} {L : Filter Y} {i : ℤ} {s : ∀ y, J.V i y} :
    s ∈ nullSub J L i ↔ ∀ᶠ y in L, s y = 0 := Iff.rfl

omit [TopologicalSpace Y] in
/-- A property of germs along the fibre of `b` over `ι x` persists near `x`. -/
theorem eventually_base {b : Y → Z} {ι : X → Z} (hι : Continuous ι) {x : X} {P : Y → Prop}
    (h : ∀ᶠ y in comap b (𝓝 (ι x)), P y) : ∀ᶠ x' in 𝓝 x, ∀ᶠ y in comap b (𝓝 (ι x')), P y := by
  rw [eventually_comap] at h
  exact (hι.continuousAt.eventually (eventually_eventually_nhds.2 h)).mono fun x' hx' =>
    eventually_comap.2 hx'

/-- The restriction along `ι` of the direct image `b_* J`, as an étale space of germs. -/
theorem exists_stalkPush (J : SheafComplex k Y) {b : Y → Z} (hb : Continuous b) {ι : X → Z}
    (hι : Continuous ι) :
    ∃ (K : SheafComplex k X) (q : ∀ i x, (∀ y, J.V i y) →ₗ[k] K.V i x),
      (∀ i x s, (Push J b (ι x)).valid i s → (fun x' => q i x' s) ∈ K.localSections i x) ∧
      (∀ i x s, (Push J b (ι x)).valid i s →
        (q i x s = 0 ↔ ∀ᶠ y in comap b (𝓝 (ι x)), s y = 0)) ∧
      (∀ i x v, ∃ s, (Push J b (ι x)).valid i s ∧ q i x s = v) ∧
      (∀ i x s, (Push J b (ι x)).valid i s →
        K.d i x (q i x s) = q (i+1) x (fun y => J.d i y (s y))) := by
  let A : ∀ i x, Submodule k (∀ y, J.V i y) := fun i x => valSub J (comap b (𝓝 (ι x))) i
  let N : ∀ i x, Submodule k (∀ y, J.V i y) := fun i x => nullSub J (comap b (𝓝 (ι x))) i
  choose Q q σ hσ hqσ hq using fun i x => exists_quot (A i x) (N i x)
  let D : ∀ i, (∀ y, J.V i y) →ₗ[k] (∀ y, J.V (i+1) y) := fun i =>
    LinearMap.pi fun y => (J.d i y).comp (LinearMap.proj y)
  have hDA : ∀ i x s, s ∈ A i x → D i s ∈ A (i+1) x := fun i x s hs =>
    mem_valSub.2 ((mem_valSub.1 hs).mono fun y hy => J.differential i y s hy)
  have hDN : ∀ i x s, s ∈ N i x → D i s ∈ N (i+1) x := fun i x s hs =>
    mem_nullSub.2 ((mem_nullSub.1 hs).mono fun y hy => (congrArg (J.d i y) hy).trans (map_zero _))
  have hNA : ∀ i x s, s ∈ N i x → s ∈ A i x := fun i x s hs =>
    (eventually_comap_nhds hb hs).mono fun y hy =>
      J.localAt i y 0 s (hy.mono fun z hz => hz.symm) (J.localSections i y).zero_mem
  have hd : ∀ i x s, s ∈ A i x → q (i+1) x (D i (σ i x (q i x s))) = q (i+1) x (D i s) := by
    intro i x s hs
    have h1 : σ i x (q i x s) - s ∈ A i x := (A i x).sub_mem (hσ i x _) hs
    have h2 : σ i x (q i x s) - s ∈ N i x := (hq i x _ h1).1 (by rw [map_sub, hqσ, sub_self])
    have h3 := (hq (i+1) x _ (hDA i x _ h1)).2 (hDN i x _ h2)
    rwa [map_sub, map_sub, sub_eq_zero] at h3
  have hAn : ∀ i x s, s ∈ A i x → ∀ᶠ x' in 𝓝 x, s ∈ A i x' := fun i x s hs =>
    eventually_base hι hs
  have hNn : ∀ i x s, s ∈ N i x → ∀ᶠ x' in 𝓝 x, s ∈ N i x' := fun i x s hs =>
    eventually_base hι hs
  let K : SheafComplex k X :=
    { V := Q
      d := fun i x => (q (i+1) x).comp ((D i).comp (σ i x))
      dd := fun i x v => by
        change q (i+1+1) x (D (i+1) (σ (i+1) x (q (i+1) x (D i (σ i x v))))) = 0
        rw [hd (i+1) x _ (hDA i x _ (hσ i x v))]
        have : D (i+1) (D i (σ i x v)) = 0 := funext fun y => J.dd i y _
        rw [this, map_zero]
      boundedBelow := by
        obtain ⟨c, hc⟩ := J.boundedBelow
        refine ⟨c, fun i hi x => ⟨fun u v => ?_⟩⟩
        have : σ i x u = σ i x v := funext fun y => (hc i hi y).elim _ _
        rw [← hqσ i x u, ← hqσ i x v, this]
      localSections := fun i x =>
        { carrier := {τ | ∃ s ∈ A i x, ∀ᶠ x' in 𝓝 x, τ x' = q i x' s}
          zero_mem' := ⟨0, (A i x).zero_mem, Eventually.of_forall fun x' => (map_zero _).symm⟩
          add_mem' := by
            rintro τ τ' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
            refine ⟨s + s', (A i x).add_mem hs hs', ?_⟩
            filter_upwards [h, h'] with x' h1 h2
            rw [Pi.add_apply, h1, h2, map_add]
          smul_mem' := by
            rintro c τ ⟨s, hs, h⟩
            refine ⟨c • s, (A i x).smul_mem c hs, ?_⟩
            filter_upwards [h] with x' h1
            rw [Pi.smul_apply, h1, map_smul] }
      localAt := by
        rintro i x τ τ' he ⟨s, hs, h⟩
        refine ⟨s, hs, ?_⟩
        filter_upwards [he, h] with x' h1 h2
        rw [← h1, h2]
      nearby := by
        rintro i x τ ⟨s, hs, h⟩
        filter_upwards [hAn i x s hs, eventually_eventually_nhds.2 h] with x' h1 h2
        exact ⟨s, h1, h2⟩
      realize := fun i x v =>
        ⟨fun x' => q i x' (σ i x v), ⟨σ i x v, hσ i x v, Eventually.of_forall fun _ => rfl⟩,
          hqσ i x v⟩
      uniqueGerm := by
        rintro i x τ ⟨s, hs, h⟩ h0
        have h1 : s ∈ N i x := (hq i x s hs).1 (h.self_of_nhds.symm.trans h0)
        filter_upwards [h, hNn i x s h1] with x' h2 h3
        rw [h2, hq i x' s (hNA i x' s h3)]
        exact h3
      differential := by
        rintro i x τ ⟨s, hs, h⟩
        refine ⟨D i s, hDA i x s hs, ?_⟩
        filter_upwards [h, hAn i x s hs] with x' h1 h2
        rw [h1]
        exact hd i x' s h2 }
  refine ⟨K, q, fun i x s hs => ⟨s, hs, Eventually.of_forall fun _ => rfl⟩,
    fun i x s hs => hq i x s hs, fun i x v => ⟨σ i x v, hσ i x v, hqσ i x v⟩,
    fun i x s hs => hd i x s hs⟩

end StalkPush

section Corollaries
variable {k X : Type} [Field k] [TopologicalSpace X] {r : ℂ → X → X} {I K : SheafComplex k X}
  {J : SheafComplex k (X × ℂ)}

/-- Ordinary part: `Transfer` with logarithm coordinate `0` on the slice. -/
theorem transfer_slice_chain (M : Specialization r I J K)
    (hr : Continuous fun q : ℂ × X => r q.1 q.2) {x : X} (hx : r 0 x = x) :
    (Over I Prod.fst (Slice X) x).Chain (Over K Prod.fst (Slice X) x)
      (Transfer M (fun _ _ => 0)) :=
  transfer_chain M hr (fun _ _ => Eventually.of_forall fun _ => ⟨rfl, continuousAt_const⟩)
    (fun _ _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl) hx

/-- Nearby part: `Transfer` with the lifted logarithm on the exponential cover. -/
theorem transfer_cover_chain (M : Specialization r I J K)
    (hr : Continuous fun q : ℂ × X => r q.1 q.2) {f : X → ℂ} (hf : Continuous f)
    (hfr : ∀ t v, f (r t v) = t * f v) {x : X} (hx : r 0 x = x) :
    (Nearby I f x).Chain (Nearby K f x) (Transfer M (LiftLog f)) :=
  transfer_chain M hr (fun _ hq => liftLog_mem hf hfr hq) (fun _ hq => liftLog_eq hf hq) hx

/-- The square ordinary → nearby commutes on all families. -/
theorem transfer_comm (M : Specialization r I J K) (f : X → ℂ) (i : ℤ)
    (s : ∀ q : X × ℂ, I.V i q.1) (q : X × ℂ) :
    Transfer M (LiftLog f) i (ToNearby I i s) q =
      ToNearby K i (Transfer M (fun _ _ => 0) i s) q := rfl

theorem exists_specialization (I : SheafComplex k X) (r : ℂ → X → X)
    (hr : Continuous fun q : ℂ × X => r q.1 q.2) :
    ∃ (J : SheafComplex k (X × ℂ)) (K : SheafComplex k X) (_ : Specialization r I J K),
      Godement K := by
  obtain ⟨J, RJ, -⟩ := exists_resolution I (a r) (continuous_a hr)
  obtain ⟨K₀, q, hq1, hq2, hq3, hq4⟩ := exists_stalkPush J continuous_b
    (ι := fun x : X => (x, (0:ℂ))) (continuous_id.prodMk continuous_const)
  obtain ⟨K, RK, hK⟩ := exists_resolution K₀ id continuous_id
  have hd : ∀ i x (u : K₀.V i x), K.d i x (RK.map i x u) = RK.map (i+1) x (K₀.d i x u) :=
    fun i x u => eventually_top.1 ((RK.quasi x).1 i (fun _ => u) trivial).2.2 ()
  have hDv : ∀ i x s, (Push J b (x, 0)).valid i s →
      (Push J b (x, 0)).valid (i+1) (fun y => J.d i y (s y)) :=
    fun i x s hs => Eventually.mono hs fun y hy => J.differential i y s hy
  refine ⟨J, K, ⟨RJ, fun i x => (RK.map i x).comp (q i x),
    fun i x s hs => RK.sections i x _ (hq1 i x s hs),
    fun x => ⟨fun i s hs => ⟨trivial, fun h0 => ?_, ?_⟩,
      fun i => ⟨fun (s : ∀ y, J.V (i+1) y) hs hB => ?_,
        fun (t : Unit → K.V (i+1) x) ht => ?_⟩⟩, RK.flabby⟩, hK⟩
  · refine eventually_top.2 fun _ => ?_
    exact (congrArg (RK.map i x) ((hq2 i x s hs).2 h0)).trans (map_zero _)
  · refine eventually_top.2 fun _ => ?_
    exact (hd i x _).trans (congrArg (RK.map (i+1) x) (hq4 i x s hs))
  · obtain ⟨hsv, hs0⟩ := hs
    obtain ⟨t, -, ht⟩ := hB
    have hcyc : (Fibre K₀ (id x)).Cycle (i+1) (fun _ => q (i+1) x s) :=
      ⟨trivial, eventually_top.2 fun _ =>
        (hq4 (i+1) x s hsv).trans ((hq2 (i+1+1) x _ (hDv (i+1) x s hsv)).2 hs0)⟩
    obtain ⟨t₀, -, ht₀⟩ := ((RK.quasi x).2 i).1 (fun _ => q (i+1) x s) hcyc ⟨t, trivial, ht⟩
    have ht₀' : K₀.d i x (t₀ ()) = q (i+1) x s := eventually_top.1 ht₀ ()
    obtain ⟨s₀, hs₀v, hs₀⟩ := hq3 i x (t₀ ())
    have h1 : q (i+1) x ((fun y => J.d i y (s₀ y)) - s) = 0 := by
      rw [map_sub, ← hq4 i x s₀ hs₀v, hs₀, ht₀', sub_self]
    have hv : (Push J b (x, 0)).valid (i+1) ((fun y => J.d i y (s₀ y)) - s) :=
      (Eventually.and (hDv i x s₀ hs₀v) hsv).mono fun y hy =>
        (J.localSections (i+1) y).sub_mem hy.1 hy.2
    exact ⟨s₀, hs₀v, ((hq2 (i+1) x _ hv).1 h1).mono fun y hy => sub_eq_zero.1 hy⟩
  · obtain ⟨u, ⟨-, hu⟩, w, -, hw⟩ := ((RK.quasi x).2 i).2 t ht
    obtain ⟨s, hsv, hs⟩ := hq3 (i+1) x (u ())
    have h1 : K₀.d (i+1) x (u ()) = 0 := eventually_top.1 hu ()
    have h2 : K.d i x (w ()) = t () - RK.map (i+1) x (u ()) := eventually_top.1 hw ()
    rw [← hs, hq4 (i+1) x s hsv] at h1
    rw [← hs] at h2
    exact ⟨s, ⟨hsv, (hq2 (i+1+1) x _ (hDv (i+1) x s hsv)).1 h1⟩, w, trivial,
      eventually_top.2 fun _ => h2⟩

end Corollaries

theorem exists_models {k X : Type} [Field k] [TopologicalSpace X] (F : SheafComplex k X)
    (p : X → X) (hp : Continuous p) (r : ℂ → X → X) (hr : Continuous fun q : ℂ × X => r q.1 q.2)
    (f : X → ℂ) (hf : Continuous f) (hfr : ∀ t v, f (r t v) = t * f v)
    (points : Set X) (hpts : ∀ x ∈ points, r 0 x = x) :
    ∃ (I K : SheafComplex k X) (J : SheafComplex k (X × ℂ)) (_ : Resolution F p I)
      (M : Specialization r I J K),
      FlabbyAlong I Prod.fst (Cover f) ∧ FlabbyAlong K Prod.fst (Cover f) ∧
      ∀ x ∈ points, Comparison M f x False := by
  obtain ⟨I, RI, hI⟩ := exists_resolution F p hp
  obtain ⟨J, K, M, hK⟩ := exists_specialization I r hr
  exact ⟨I, K, J, RI, M, flabby_cover hI hf, flabby_cover hK hf, fun x hx =>
    ⟨transfer_slice_chain M hr (hpts x hx), transfer_cover_chain M hr hf hfr (hpts x hx),
      fun i s _ => Eventually.of_forall fun q => transfer_comm M f i s q, False.elim⟩⟩

/-- The differentials of `φ` at `z` are independent on the tangent space of `S`. -/
def Indep {n m : ℕ} (S : Set (Space n)) (z : Space n) (φ : Fin m → Space n → ℝ) : Prop :=
  ∀ c : Fin m → ℝ, c ≠ 0 → ∃ w ∈ tangentConeAt ℂ S z, ∑ i, c i * fderiv ℝ (φ i) z w ≠ 0

theorem whitney_ev {n : ℕ} {S T : Set (Space n)} (hW : WhitneyB S T) {x : Space n} (hx : x ∈ T)
    {u v : ℕ → Space n} (h : ∀ᶠ j in atTop, u j ∈ S ∧ v j ∈ T)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun j => Metric.infDist (u j - v j) (tangentConeAt ℂ S (u j)) /
      ‖u j - v j‖) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  exact (tendsto_add_atTop_iff_nat K).1 (hW x hx (fun j => u (j+K)) (fun j => v (j+K))
    (fun j => hK _ (Nat.le_add_left _ _)) ((tendsto_add_atTop_iff_nat K).2 hu)
    ((tendsto_add_atTop_iff_nat K).2 hv))

theorem secant_tendsto {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {a : E} (hf : HasStrictFDerivAt f f' a)
    {p q : ℕ → E} {r : ℕ → ℝ} {ω : E}
    (hp : Tendsto p atTop (𝓝 a)) (hq : Tendsto q atTop (𝓝 a))
    (hω : Tendsto (fun k => (r k)⁻¹ • (p k - q k)) atTop (𝓝 ω)) :
    Tendsto (fun k => (r k)⁻¹ • (f (p k) - f (q k))) atTop (𝓝 (f' ω)) := by
  have h := hf.isLittleO.comp_tendsto (hp.prodMk_nhds hq)
  have h1 : (fun k => (r k)⁻¹ • (f (p k) - f (q k) - f' (p k - q k))) =o[atTop]
      fun k => (r k)⁻¹ • (p k - q k) :=
    (Asymptotics.isBigO_refl (fun k => (r k)⁻¹) atTop).smul_isLittleO h
  have h2 : Tendsto (fun k => (r k)⁻¹ • (f (p k) - f (q k) - f' (p k - q k))) atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).1 (h1.trans_isBigO (hω.isBigO_one ℝ))
  have h3 := h2.add ((f'.continuous.tendsto ω).comp hω)
  rw [zero_add] at h3
  refine h3.congr fun k => ?_
  simp only [Function.comp_apply, map_smul, ← smul_add]
  congr 1
  abel

theorem exists_cone_approx {n : ℕ} {S : Set (Space n)} {u v : ℕ → Space n} {r : ℕ → ℝ}
    {ω : Space n} (hr : ∀ k, 0 < r k) (hu : ∀ k, u k ∈ S) (hne : ∀ᶠ k in atTop, u k ≠ v k)
    (hlim : Tendsto (fun k => (r k)⁻¹ • (u k - v k)) atTop (𝓝 ω))
    (hd : Tendsto (fun j => Metric.infDist (u j - v j) (tangentConeAt ℂ S (u j)) /
      ‖u j - v j‖) atTop (𝓝 0)) :
    ∃ w : ℕ → Space n, (∀ k, w k ∈ tangentConeAt ℂ S (u k)) ∧
      Tendsto (fun k => (r k)⁻¹ • w k) atTop (𝓝 ω) := by
  have h0 : ∀ k : ℕ, ∃ w ∈ tangentConeAt ℂ S (u k), dist (u k - v k) w <
      Metric.infDist (u k - v k) (tangentConeAt ℂ S (u k)) + r k * (1 / ((k : ℝ) + 1)) := fun k =>
    (Metric.infDist_lt_iff ⟨0, zero_mem_tangentConeAt (subset_closure (hu k))⟩).1
      (lt_add_of_pos_right _ (mul_pos (hr k) (by positivity)))
  choose w hw hwd using h0
  refine ⟨w, hw, ?_⟩
  have key : Tendsto (fun k => (r k)⁻¹ • w k - (r k)⁻¹ • (u k - v k)) atTop (𝓝 0) := by
    have hb : Tendsto (fun k : ℕ => Metric.infDist (u k - v k) (tangentConeAt ℂ S (u k)) /
        ‖u k - v k‖ * ‖(r k)⁻¹ • (u k - v k)‖ + 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (hd.mul hlim.norm).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hne] with k hk
    have h1 : ‖u k - v k‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hk)
    have hrk := hr k
    rw [← smul_sub, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hrk.le,
      ← dist_eq_norm, dist_comm]
    calc (r k)⁻¹ * dist (u k - v k) (w k)
        ≤ (r k)⁻¹ * (Metric.infDist (u k - v k) (tangentConeAt ℂ S (u k)) +
            r k * (1 / ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (hwd k).le (inv_nonneg.2 hrk.le)
      _ = _ := by field_simp
  simpa using key.add hlim

theorem tube_limit_identity {n d c : ℕ} {S T : Set (Space n)} {x : Space n} (hxT : x ∈ T)
    (hW : WhitneyB S T) (hST : Disjoint S T)
    (χ : OpenPartialHomeomorph (Space n) ((Fin d → ℝ) × (Fin c → ℝ)))
    (hx : x ∈ χ.source) (hx0 : χ x = 0) (hC : ContDiffAt ℝ 1 χ x)
    (χ' : Space n ≃L[ℝ] (Fin d → ℝ) × (Fin c → ℝ))
    (hχ' : HasStrictFDerivAt χ (χ' : Space n →L[ℝ] (Fin d → ℝ) × (Fin c → ℝ)) x)
    (hT : ∀ z ∈ χ.source, z ∈ T ↔ (χ z).2 = 0)
    {z : ℕ → Space n} {a : ℕ → Fin d → ℝ} {b : ℕ → ℝ} {ν : ℕ → Fin c → ℝ} {r : ℕ → ℝ}
    {a₀ : Fin d → ℝ} {b₀ : ℝ} {ν₀ : Fin c → ℝ}
    (hz : Tendsto z atTop (𝓝 x)) (hzS : ∀ k, z k ∈ S) (hr : ∀ k, 0 < r k)
    (hr0 : Tendsto r atTop (𝓝 0)) (hzν : ∀ k, (χ (z k)).2 = r k • ν k)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) (hν : Tendsto ν atTop (𝓝 ν₀))
    (hann : ∀ k, ∀ w ∈ tangentConeAt ℂ S (z k),
      ∑ i, a k i * (fderiv ℝ χ (z k) w).1 i +
        b k * ∑ j, ν k j * (fderiv ℝ χ (z k) w).2 j = 0)
    (e : Fin d → ℝ) : ∑ i, a₀ i * (-e i) + b₀ * ∑ j, ν₀ j * ν₀ j = 0 := by
  have hp : Tendsto (fun k => χ (z k)) atTop (𝓝 0) := by
    have := (χ.continuousAt hx).tendsto.comp hz
    rwa [hx0] at this
  have hq : Tendsto (fun k => ((χ (z k)).1 + r k • e, (0 : Fin c → ℝ))) atTop (𝓝 0) := by
    have h1 := ((continuous_fst.tendsto _).comp hp).add (hr0.smul_const e)
    have h2 := h1.prodMk_nhds (tendsto_const_nhds (x := (0 : Fin c → ℝ)))
    rw [show ((0 : (Fin d → ℝ) × (Fin c → ℝ)).1 + (0 : ℝ) • e, (0 : Fin c → ℝ)) = 0 by simp] at h2
    exact h2
  have ht0 : (0 : (Fin d → ℝ) × (Fin c → ℝ)) ∈ χ.target := hx0 ▸ χ.map_source hx
  have hs0 : χ.symm 0 = x := by rw [← hx0]; exact χ.left_inv hx
  have hsd : HasStrictFDerivAt χ.symm
      (χ'.symm : (Fin d → ℝ) × (Fin c → ℝ) →L[ℝ] Space n) 0 :=
    χ.hasStrictFDerivAt_symm ht0 (by rw [hs0]; exact hχ')
  have hqT := hq.eventually (χ.open_target.mem_nhds ht0)
  have hzs : ∀ᶠ k in atTop, z k ∈ χ.source := hz.eventually (χ.open_source.mem_nhds hx)
  have hv : Tendsto (fun k => χ.symm ((χ (z k)).1 + r k • e, (0 : Fin c → ℝ))) atTop (𝓝 x) := by
    have := hsd.continuousAt.tendsto.comp hq
    rwa [hs0] at this
  have hvT : ∀ᶠ k in atTop, χ.symm ((χ (z k)).1 + r k • e, (0 : Fin c → ℝ)) ∈ T := by
    filter_upwards [hqT] with k hk
    refine (hT _ (χ.map_target hk)).2 ?_
    rw [χ.right_inv hk]
  have hne : ∀ᶠ k in atTop, z k ≠ χ.symm ((χ (z k)).1 + r k • e, (0 : Fin c → ℝ)) :=
    hvT.mono fun k hk h => Set.disjoint_left.1 hST (hzS k) (h ▸ hk)
  have hpq : Tendsto (fun k => (r k)⁻¹ • (χ (z k) - ((χ (z k)).1 + r k • e, (0 : Fin c → ℝ))))
      atTop (𝓝 (-e, ν₀)) := by
    have h1 : Tendsto (fun k => (-e, ν k)) atTop (𝓝 (-e, ν₀)) :=
      (tendsto_const_nhds (x := -e)).prodMk_nhds hν
    refine h1.congr fun k => ?_
    have hrk := (hr k).ne'
    refine Prod.ext ?_ ?_
    · simp [smul_smul, inv_mul_cancel₀ hrk]
    · simp [hzν k, smul_smul, inv_mul_cancel₀ hrk]
  have hlim := secant_tendsto hsd hp hq hpq
  have hlim' : Tendsto (fun k => (r k)⁻¹ • (z k -
      χ.symm ((χ (z k)).1 + r k • e, (0 : Fin c → ℝ)))) atTop (𝓝 (χ'.symm (-e, ν₀))) := by
    refine hlim.congr' (hzs.mono fun k hk => ?_)
    simp only [χ.left_inv hk]
  have hd := whitney_ev hW hxT (hvT.mono fun k hk => ⟨hzS k, hk⟩) hz hv
  obtain ⟨w, hw, hwl⟩ := exists_cone_approx hr hzS hne hlim' hd
  have hD : Tendsto (fun k => fderiv ℝ χ (z k)) atTop
      (𝓝 (χ' : Space n →L[ℝ] (Fin d → ℝ) × (Fin c → ℝ))) := by
    have := (hC.continuousAt_fderiv one_ne_zero).tendsto.comp hz
    rwa [hχ'.hasFDerivAt.fderiv] at this
  have hDw : Tendsto (fun k => fderiv ℝ χ (z k) ((r k)⁻¹ • w k)) atTop (𝓝 (-e, ν₀)) := by
    have := (isBoundedBilinearMap_apply.continuous.tendsto
      ((χ' : Space n →L[ℝ] (Fin d → ℝ) × (Fin c → ℝ)), χ'.symm (-e, ν₀))).comp
      (hD.prodMk_nhds hwl)
    simpa [Function.comp_def] using this
  have h0 : ∀ k, ∑ i, a k i * (fderiv ℝ χ (z k) ((r k)⁻¹ • w k)).1 i +
      b k * ∑ j, ν k j * (fderiv ℝ χ (z k) ((r k)⁻¹ • w k)).2 j = 0 := by
    intro k
    have h1 := congrArg (fun t => (r k)⁻¹ * t) (hann k _ (hw k))
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    simp only [mul_add, Finset.mul_sum, mul_zero] at h1 ⊢
    rw [← h1]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
  have hL : Tendsto (fun k => ∑ i, a k i * (fderiv ℝ χ (z k) ((r k)⁻¹ • w k)).1 i +
      b k * ∑ j, ν k j * (fderiv ℝ χ (z k) ((r k)⁻¹ • w k)).2 j) atTop
      (𝓝 (∑ i, a₀ i * (-e i) + b₀ * ∑ j, ν₀ j * ν₀ j)) := by
    refine (tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.1 ha i).mul ?_).add
      (hb.mul (tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.1 hν j).mul ?_))
    · exact tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hDw) i
    · exact tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hDw) j
  simp only [h0] at hL
  exact tendsto_nhds_unique hL tendsto_const_nhds

theorem bad_coeff {n d c : ℕ} {S : Set (Space n)} {χ : Space n → (Fin d → ℝ) × (Fin c → ℝ)}
    {z : Space n} (hd : DifferentiableAt ℝ χ z) (hr : (χ z).2 ≠ 0)
    (h : ¬ Indep S z (Fin.snoc (α := fun _ => Space n → ℝ) (fun i z => (χ z).1 i)
          (fun z => ∑ j, (χ z).2 j ^ 2))) :
    ∃ A : (Fin d → ℝ) × ℝ, ‖A‖ = 1 ∧ ∀ w ∈ tangentConeAt ℂ S z,
      ∑ i, A.1 i * (fderiv ℝ χ z w).1 i +
        A.2 * ∑ j, (‖(χ z).2‖⁻¹ • (χ z).2) j * (fderiv ℝ χ z w).2 j = 0 := by
  unfold Indep at h
  push Not at h
  obtain ⟨C, hC0, hC⟩ := h
  have hr' : 0 < ‖(χ z).2‖ := norm_pos_iff.2 hr
  obtain ⟨B, hBd⟩ : ∃ B : (Fin d → ℝ) × ℝ,
    B = (fun i => C (Fin.castSucc i), 2 * ‖(χ z).2‖ * C (Fin.last d)) := ⟨_, rfl⟩
  have hB : B ≠ 0 := by
    intro h0
    apply hC0
    rw [hBd] at h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa [hr'.ne', hr] using h2
    · exact congrFun h1 i
  have hBn : 0 < ‖B‖ := norm_pos_iff.2 hB
  refine ⟨‖B‖⁻¹ • B, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hBn.ne'],
    fun w hw => ?_⟩
  have h3 := hC w hw
  rw [Fin.sum_univ_castSucc] at h3
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at h3
  have hf := hd.hasFDerivAt
  have e1 : ∀ i, HasFDerivAt (fun z => (χ z).1 i) ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin d => ℝ) i).comp ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin c → ℝ)).comp
        (fderiv ℝ χ z))) z := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.comp z
      ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin c → ℝ)).hasFDerivAt.comp z hf)
  have e2 : ∀ i, HasFDerivAt (fun z => (χ z).2 i) ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin c => ℝ) i).comp ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin c → ℝ)).comp
        (fderiv ℝ χ z))) z := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c => ℝ) i).hasFDerivAt.comp z
      ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin c → ℝ)).hasFDerivAt.comp z hf)
  have e3 := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (e2 j).pow 2
  rw [e3.fderiv] at h3
  simp only [(e1 _).fderiv] at h3
  have h4 := congrArg (fun t => ‖B‖⁻¹ * t) h3
  simp only [mul_zero, mul_add, Finset.mul_sum] at h4
  rw [← h4]
  simp only [Finset.mul_sum, _root_.sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [hBd]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [hBd]
    field_simp

theorem indep_near {n d c : ℕ} {S T : Set (Space n)} {x : Space n} (hxT : x ∈ T)
    (hW : WhitneyB S T) (hST : Disjoint S T)
    (χ : OpenPartialHomeomorph (Space n) ((Fin d → ℝ) × (Fin c → ℝ)))
    (hx : x ∈ χ.source) (hx0 : χ x = 0) (hC : ContDiffAt ℝ 1 χ x)
    (χ' : Space n ≃L[ℝ] (Fin d → ℝ) × (Fin c → ℝ))
    (hχ' : HasStrictFDerivAt χ (χ' : Space n →L[ℝ] (Fin d → ℝ) × (Fin c → ℝ)) x)
    (hT : ∀ z ∈ χ.source, z ∈ T ↔ (χ z).2 = 0) :
    ∀ᶠ z in 𝓝[S] x, Indep S z (Fin.snoc (α := fun _ => Space n → ℝ) (fun i z => (χ z).1 i)
          (fun z => ∑ j, (χ z).2 j ^ 2)) := by
  by_contra hcon
  have hcon := Filter.not_eventually.1 hcon
  have hev : ∀ᶠ z in 𝓝[S] x, z ∈ S ∧ z ∈ χ.source ∧ ContDiffAt ℝ 1 χ z := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (χ.open_source.mem_nhds hx),
      nhdsWithin_le_nhds (hC.eventually (by simp))] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨z, hz, hzP⟩ := exists_seq_forall_of_frequently (hcon.and_eventually hev)
  have hzS : ∀ k, z k ∈ S := fun k => (hzP k).2.1
  have hzx : Tendsto z atTop (𝓝 x) := hz.mono_right nhdsWithin_le_nhds
  have hn : ∀ k, (χ (z k)).2 ≠ 0 := fun k h =>
    Set.disjoint_left.1 hST (hzS k) ((hT _ (hzP k).2.2.1).2 h)
  have hbad := fun k => bad_coeff ((hzP k).2.2.2.differentiableAt one_ne_zero) (hn k) (hzP k).1
  choose A hA1 hA using hbad
  have hν1 : ∀ k, ‖‖(χ (z k)).2‖⁻¹ • (χ (z k)).2‖ = 1 := fun k => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hn k))]
  obtain ⟨l, hl, ψ, hψ, hlim⟩ :=
    ((isCompact_sphere (0 : (Fin d → ℝ) × ℝ) 1).prod
      (isCompact_sphere (0 : Fin c → ℝ) 1)).tendsto_subseq
      (x := fun k => (A k, ‖(χ (z k)).2‖⁻¹ • (χ (z k)).2))
      (fun k => ⟨by simpa using hA1 k, by simpa using hν1 k⟩)
  have hr0 : Tendsto (fun k => ‖(χ (z (ψ k))).2‖) atTop (𝓝 0) := by
    have h1 := ((continuous_snd.norm.tendsto (χ x)).comp ((χ.continuousAt hx).tendsto.comp
      (hzx.comp hψ.tendsto_atTop)))
    simpa [hx0, Function.comp_def] using h1
  have hA' : Tendsto (fun k => A (ψ k)) atTop (𝓝 l.1) := (continuous_fst.tendsto l).comp hlim
  have main := tube_limit_identity hxT hW hST χ hx hx0 hC χ' hχ' hT (z := fun k => z (ψ k))
    (a := fun k => (A (ψ k)).1) (b := fun k => (A (ψ k)).2)
    (ν := fun k => ‖(χ (z (ψ k))).2‖⁻¹ • (χ (z (ψ k))).2) (r := fun k => ‖(χ (z (ψ k))).2‖)
    (hzx.comp hψ.tendsto_atTop) (fun k => hzS _) (fun k => norm_pos_iff.2 (hn _)) hr0
    (fun k => by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hn _)), one_smul])
    ((continuous_fst.tendsto l.1).comp hA') ((continuous_snd.tendsto l.1).comp hA')
    ((continuous_snd.tendsto l).comp hlim) (fun k => hA _)
  have hl1 : ‖l.1‖ = 1 := by simpa using hl.1
  have hl2 : ‖l.2‖ = 1 := by simpa using hl.2
  have hsq : ∑ j, l.2 j * l.2 j ≠ 0 := by
    intro h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (l.2 j))).1 h
    have h2 : l.2 = 0 := by
      ext j
      exact mul_self_eq_zero.1 (h1 j (Finset.mem_univ j))
    simp [h2] at hl2
  have hb : l.1.2 = 0 := by
    have h1 := main 0
    simpa [hsq] using h1
  have ha : l.1.1 = 0 := by
    have h1 := main (-l.1.1)
    rw [hb] at h1
    simp only [Pi.neg_apply, neg_neg, zero_mul, add_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (l.1.1 j))).1 h1
    ext j
    exact mul_self_eq_zero.1 (h2 j (Finset.mem_univ j))
  have : l.1 = 0 := Prod.ext ha hb
  simp [this] at hl1

theorem continuousOn_fderiv_of_holo {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    {g : Space n → Space n} (hg : DifferentiableOn ℂ g U) : ContinuousOn (fderiv ℂ g) U := by
  rw [continuousOn_clm_apply]
  intro v z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨ρ, hρ, hρU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  have huc := (isCompact_closedBall z₀ ρ).uniformContinuousOn_of_continuous
    (hg.continuousOn.mono hρU)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨R, hR, hRv⟩ : ∃ R : ℝ, 0 < R ∧ R * ‖v‖ ≤ ρ / 2 := by
    refine ⟨ρ / 2 / (‖v‖ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := huc (ε * R / 2) (by positivity)
  refine ⟨min δ (ρ / 2), by positivity, fun {z} hzd => ?_⟩
  have hmem : ∀ y, dist y z₀ ≤ ρ / 2 → ∀ t : ℂ, ‖t‖ ≤ R →
      y + t • v ∈ Metric.closedBall z₀ ρ := by
    intro y hy t ht
    rw [Metric.mem_closedBall]
    calc dist (y + t • v) z₀ ≤ dist (y + t • v) y + dist y z₀ := dist_triangle _ _ _
      _ ≤ ρ / 2 + ρ / 2 := by
        refine add_le_add ?_ hy
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
        exact (mul_le_mul_of_nonneg_right ht (norm_nonneg v)).trans hRv
      _ = ρ := by ring
  have hz1 : dist z z₀ ≤ ρ / 2 := (hzd.trans_le (min_le_right _ _)).le
  have hz2 : dist z z₀ < δ := hzd.trans_le (min_le_left _ _)
  have hz3 : dist z₀ z₀ ≤ ρ / 2 := by rw [dist_self]; positivity
  have hder : ∀ y, dist y z₀ ≤ ρ / 2 → ∀ t : ℂ, ‖t‖ ≤ R →
      HasDerivAt (fun t : ℂ => g (y + t • v)) (fderiv ℂ g (y + t • v) v) t := by
    intro y hy t ht
    have hyU := hρU (hmem y hy t ht)
    have h1 : HasFDerivAt g (fderiv ℂ g (y + t • v)) (y + t • v) :=
      ((hg _ hyU).differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℂ => y + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    exact h1.comp_hasDerivAt t h2
  have hf : ∀ t : ℂ, ‖t‖ ≤ R → HasDerivAt (fun t : ℂ => g (z + t • v) - g (z₀ + t • v))
      (fderiv ℂ g (z + t • v) v - fderiv ℂ g (z₀ + t • v) v) t := fun t ht =>
    (hder z hz1 t ht).fun_sub (hder z₀ hz3 t ht)
  have hdc : DiffContOnCl ℂ (fun t : ℂ => g (z + t • v) - g (z₀ + t • v)) (Metric.ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR.ne']
    intro t ht
    exact (hf t (by simpa using ht)).differentiableAt.differentiableWithinAt
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdc (C := ε * R / 2)
    (fun t ht => by
      have ht' : ‖t‖ ≤ R := by simpa using (mem_sphere_iff_norm.1 ht).le
      rw [← dist_eq_norm]
      refine (hδu _ (hmem z hz1 t ht') _ (hmem z₀ hz3 t ht') ?_).le
      rwa [dist_add_right])
  rw [(hf 0 (by simpa using hR.le)).deriv] at hb
  simp only [zero_smul, add_zero] at hb
  rw [dist_eq_norm]
  calc _ ≤ ε * R / 2 / R := hb
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

theorem contDiffAt_of_holo {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    {g : Space n → Space n} (hg : DifferentiableOn ℂ g U) {z : Space n} (hz : z ∈ U) :
    ContDiffAt ℝ 1 g z := by
  have h : ContDiffOn ℂ (0 + 1) g U := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hg, by simp, contDiffOn_zero.2 (continuousOn_fderiv_of_holo hU hg)⟩
  rw [zero_add] at h
  exact (h.contDiffAt (hU.mem_nhds hz)).restrict_scalars ℝ

theorem chart_deriv {n : ℕ} {U V : Set (Space n)} (hU : IsOpen U) (hV : IsOpen V)
    {g h : Space n → Space n} (hg : DifferentiableOn ℂ g U) (hh : DifferentiableOn ℂ h V)
    (hgU : MapsTo g U V) (hl : LeftInvOn h g U) (hr : LeftInvOn g h V)
    {x : Space n} (hx : x ∈ U) :
    ∃ A : Space n ≃L[ℂ] Space n, HasFDerivAt g (A : Space n →L[ℂ] Space n) x := by
  have hg' : HasFDerivAt g (fderiv ℂ g x) x :=
    ((hg x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hgx := hgU hx
  have hh' : HasFDerivAt h (fderiv ℂ h (g x)) (g x) :=
    ((hh _ hgx).differentiableAt (hV.mem_nhds hgx)).hasFDerivAt
  have h1 : (fderiv ℂ h (g x)).comp (fderiv ℂ g x) = ContinuousLinearMap.id ℂ (Space n) := by
    refine (hh'.comp x hg').unique ((hasFDerivAt_id x).congr_of_eventuallyEq ?_)
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hl hy
  have hg'' : HasFDerivAt g (fderiv ℂ g x) (h (g x)) := by rw [hl hx]; exact hg'
  have h2 : (fderiv ℂ g x).comp (fderiv ℂ h (g x)) = ContinuousLinearMap.id ℂ (Space n) := by
    refine (hg''.comp (g x) hh').unique ((hasFDerivAt_id (g x)).congr_of_eventuallyEq ?_)
    filter_upwards [hV.mem_nhds hgx] with y hy
    exact hr hy
  exact ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℂ g x) (fderiv ℂ h (g x))
    (fun w => by simpa using DFunLike.congr_fun h1 w)
    (fun w => by simpa using DFunLike.congr_fun h2 w), hg'⟩

theorem tangentCone_submodule {n : ℕ} (L : Submodule ℂ (Space n)) {p : Space n} (hp : p ∈ L) :
    tangentConeAt ℂ (L : Set (Space n)) p ⊆ L := by
  intro w hw
  obtain ⟨α, l, hl, c, d, -, hd, hcd⟩ := exists_fun_of_mem_tangentConeAt hw
  refine (Submodule.closed_of_finiteDimensional L).mem_of_tendsto hcd (hd.mono fun k hk => ?_)
  have : d k ∈ L := by simpa using L.sub_mem hk hp
  exact L.smul_mem _ this

theorem tangent_mem {n : ℕ} {U T : Set (Space n)} (hU : IsOpen U) {g : Space n → Space n}
    (L : Submodule ℂ (Space n)) {x : Space n} (hx : x ∈ U) (hxT : x ∈ T)
    (hTL : ∀ y ∈ U, (y ∈ T ↔ g y ∈ L)) {A : Space n →L[ℂ] Space n} (hA : HasFDerivAt g A x)
    {w : Space n} (hw : w ∈ tangentConeAt ℂ T x) : A w ∈ L := by
  rw [← tangentConeAt_inter_nhds (hU.mem_nhds hx)] at hw
  have h1 := (hA.hasFDerivWithinAt (s := T ∩ U)).mapsTo_tangent_cone hw
  refine tangentCone_submodule L ((hTL x hx).1 hxT) (tangentConeAt_mono ?_ h1)
  rintro _ ⟨y, hy, rfl⟩
  exact (hTL y hy.2).1 hy.1

theorem linear_data {n m : ℕ} (L : Submodule ℂ (Space n)) (A : Space n ≃L[ℂ] Space n)
    (Φ : Fin m → Space n →L[ℝ] ℝ) :
    ∃ (s c : ℕ) (q : Space n →L[ℝ] (Fin s → ℝ)) (π : Space n →L[ℝ] (Fin c → ℝ)),
      (∀ y, π y = 0 ↔ y ∈ L) ∧ Function.Surjective π ∧
      (∀ w, A w ∈ L → (∀ i, Φ i w = 0) → q w = 0 → w = 0) ∧
      ∀ y, ∃ w, A w ∈ L ∧ (∀ i, Φ i w = 0) ∧ q w = y := by
  let L' : Submodule ℝ (Space n) := L.restrictScalars ℝ
  let A' : Space n →ₗ[ℝ] Space n := ((A : Space n →L[ℂ] Space n) : Space n →ₗ[ℂ] Space n).restrictScalars ℝ
  let Φ' : Space n →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i => (Φ i : Space n →ₗ[ℝ] ℝ)
  let K₀ : Submodule ℝ (Space n) := L'.comap A' ⊓ LinearMap.ker Φ'
  have hK₀ : ∀ w, w ∈ K₀ ↔ A w ∈ L ∧ ∀ i, Φ i w = 0 := by
    intro w
    refine ⟨fun h => ⟨h.1, fun i => congrFun (LinearMap.mem_ker.1 h.2) i⟩,
      fun h => ⟨h.1, LinearMap.mem_ker.2 (funext h.2)⟩⟩
  obtain ⟨p₀, hp₀⟩ := LinearMap.exists_leftInverse_of_injective K₀.subtype K₀.ker_subtype
  have hp : ∀ w : K₀, p₀ w = w := fun w => DFunLike.congr_fun hp₀ w
  let eK := (Module.finBasis ℝ K₀).equivFun
  let eQ := (Module.finBasis ℝ (Space n ⧸ L')).equivFun
  refine ⟨Module.finrank ℝ K₀, Module.finrank ℝ (Space n ⧸ L'),
    LinearMap.toContinuousLinearMap (eK.toLinearMap ∘ₗ p₀),
    LinearMap.toContinuousLinearMap (eQ.toLinearMap ∘ₗ L'.mkQ), ?_, ?_, ?_, ?_⟩
  · intro y
    have h1 : eQ (L'.mkQ y) = 0 ↔ L'.mkQ y = 0 := eQ.map_eq_zero_iff
    have h2 : L'.mkQ y = 0 ↔ y ∈ L' := by simp
    exact h1.trans h2
  · exact eQ.surjective.comp L'.mkQ_surjective
  · intro w hw hΦ hq
    have h1 : eK (p₀ w) = 0 := hq
    have h2 : p₀ w = 0 := eK.map_eq_zero_iff.1 h1
    have h3 := hp ⟨w, (hK₀ w).2 ⟨hw, hΦ⟩⟩
    have h4 : (⟨w, (hK₀ w).2 ⟨hw, hΦ⟩⟩ : K₀) = 0 := h3.symm.trans h2
    exact congrArg Subtype.val h4
  · intro y
    obtain ⟨w, hw⟩ := eK.surjective y
    refine ⟨w, ((hK₀ _).1 w.2).1, ((hK₀ _).1 w.2).2, ?_⟩
    change eK (p₀ w) = y
    rw [hp, hw]

theorem functionals_surj {n m : ℕ} (L : Submodule ℂ (Space n)) (A : Space n ≃L[ℂ] Space n)
    (Φ : Fin m → Space n →L[ℝ] ℝ)
    (hind : ∀ c : Fin m → ℝ, c ≠ 0 → ∃ w, A w ∈ L ∧ ∑ i, c i * Φ i w ≠ 0)
    (y : Fin m → ℝ) : ∃ w, A w ∈ L ∧ ∀ i, Φ i w = y i := by
  let L' : Submodule ℝ (Space n) := L.restrictScalars ℝ
  let A' : Space n →ₗ[ℝ] Space n := ((A : Space n →L[ℂ] Space n) : Space n →ₗ[ℂ] Space n).restrictScalars ℝ
  let Φ' : Space n →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i => (Φ i : Space n →ₗ[ℝ] ℝ)
  have htop : (L'.comap A').map Φ' = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hfs : ∀ y, f y = ∑ i, f (Pi.single i 1) * y i := by
      intro y
      conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    have hc0 : (fun i => f (Pi.single i 1)) ≠ 0 := by
      intro h0
      apply hf0
      refine LinearMap.ext fun y => ?_
      rw [hfs]
      exact Finset.sum_eq_zero fun i _ => by rw [congrFun h0 i]; simp
    obtain ⟨w, hw, hne0⟩ := hind _ hc0
    apply hne0
    have h1 := hf (Submodule.mem_map_of_mem (f := Φ') (show w ∈ L'.comap A' from hw))
    rw [LinearMap.mem_ker, hfs] at h1
    exact h1
  have hy : y ∈ (L'.comap A').map Φ' := htop ▸ Submodule.mem_top
  obtain ⟨w, hw, hwy⟩ := hy
  exact ⟨w, hw, fun i => congrFun hwy i⟩

theorem linear_completion {n m : ℕ} (L : Submodule ℂ (Space n)) (A : Space n ≃L[ℂ] Space n)
    (Φ : Fin m → Space n →L[ℝ] ℝ)
    (hind : ∀ c : Fin m → ℝ, c ≠ 0 → ∃ w, A w ∈ L ∧ ∑ i, c i * Φ i w ≠ 0) :
    ∃ (s c : ℕ) (q : Space n →L[ℝ] (Fin s → ℝ)) (π : Space n →L[ℝ] (Fin c → ℝ)),
      (∀ y, π y = 0 ↔ y ∈ L) ∧
      Function.Bijective (fun w : Space n =>
        ((Fin.append (fun i => Φ i w) (q w) : Fin (m + s) → ℝ), π (A w))) := by
  obtain ⟨s, c, q, π, hπ, hπs, hq, hqs⟩ := linear_data L A Φ
  refine ⟨s, c, q, π, hπ, ?_, ?_⟩
  · intro w₁ w₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    refine sub_eq_zero.1 (hq (w₁ - w₂) ?_ (fun i => ?_) ?_)
    · rw [← hπ, map_sub, map_sub, h2, sub_self]
    · have h3 := congrFun h1 (Fin.castAdd s i)
      simp only [Fin.append_left] at h3
      rw [map_sub, h3, sub_self]
    · ext j
      have h3 := congrFun h1 (Fin.natAdd m j)
      simp only [Fin.append_right] at h3
      rw [map_sub, Pi.sub_apply, h3, sub_self, Pi.zero_apply]
  · rintro ⟨y, γ⟩
    obtain ⟨u, hu⟩ := hπs γ
    obtain ⟨w₂, hw₂, hΦ₂⟩ := functionals_surj L A Φ hind
      (fun i => y (Fin.castAdd s i) - Φ i (A.symm u))
    obtain ⟨w₃, hw₃, hΦ₃, hq₃⟩ := hqs (fun j => y (Fin.natAdd m j) - q (A.symm u + w₂) j)
    refine ⟨A.symm u + w₂ + w₃, Prod.ext ?_ ?_⟩
    · ext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [Fin.append_left, map_add, hΦ₂, hΦ₃]
        ring
      · simp only [Fin.append_right]
        rw [map_add, Pi.add_apply, hq₃]
        ring
    · change π (A (A.symm u + w₂ + w₃)) = γ
      rw [map_add, map_add, map_add, map_add, A.apply_symm_apply, (hπ _).2 hw₂, (hπ _).2 hw₃, hu]
      simp

theorem exists_chart {n m : ℕ} {T : Set (Space n)} (hS : Stratum T) {x : Space n} (hx : x ∈ T)
    (φ : Fin m → Space n → ℝ) (hφ : ∀ i, ContDiffAt ℝ 1 (φ i) x) (hφ0 : ∀ i, φ i x = 0)
    (hind : Indep T x φ) :
    ∃ (d c : ℕ) (hmd : m ≤ d)
      (χ : OpenPartialHomeomorph (Space n) ((Fin d → ℝ) × (Fin c → ℝ)))
      (χ' : Space n ≃L[ℝ] (Fin d → ℝ) × (Fin c → ℝ)),
      x ∈ χ.source ∧ χ x = 0 ∧ (∀ z ∈ χ.source, ContDiffAt ℝ 1 χ z) ∧
      HasStrictFDerivAt χ (χ' : Space n →L[ℝ] (Fin d → ℝ) × (Fin c → ℝ)) x ∧
      (∀ z ∈ χ.source, ∀ i : Fin m, (χ z).1 (Fin.castLE hmd i) = φ i z) ∧
      (∀ z ∈ χ.source, z ∈ T ↔ (χ z).2 = 0) := by
  obtain ⟨U, V, g, h, L, hU, hV, hxU, hg, hh, hgU, hhV, hl, hr, hTL⟩ := hS.2.2.2 x hx
  obtain ⟨A, hA⟩ := chart_deriv hU hV hg hh hgU hl hr hxU
  obtain ⟨s, c, q, π, hπ, hbij⟩ := linear_completion L A (fun i => fderiv ℝ (φ i) x) (by
    intro C hC
    obtain ⟨w, hw, hne⟩ := hind C hC
    exact ⟨w, tangent_mem hU L hxU hx hTL hA hw, hne⟩)
  have hAR : HasFDerivAt g ((A : Space n →L[ℂ] Space n).restrictScalars ℝ) x :=
    hA.restrictScalars ℝ
  obtain ⟨F, hF⟩ : ∃ F : Space n → (Fin (m + s) → ℝ) × (Fin c → ℝ),
    F = fun z => (Fin.append (fun i => φ i z) (q (z - x)), π (g z)) := ⟨_, rfl⟩
  have hFC : ∀ z, z ∈ U → (∀ i, ContDiffAt ℝ 1 (φ i) z) → ContDiffAt ℝ 1 F z := by
    intro z hzU hz
    rw [hF]
    refine ContDiffAt.prodMk (contDiffAt_pi.2 fun i => ?_)
      (π.contDiff.contDiffAt.comp z (contDiffAt_of_holo hU hg hzU))
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hz i
    · simp only [Fin.append_right]
      exact contDiffAt_pi.1 (q.contDiff.contDiffAt.comp z
        (contDiffAt_id.sub contDiffAt_const)) j
  let Ψ₁ : Fin (m + s) → Space n →L[ℝ] ℝ := Fin.append (fun i => fderiv ℝ (φ i) x)
    (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) j).comp q)
  let Ψ : Space n →L[ℝ] (Fin (m + s) → ℝ) × (Fin c → ℝ) :=
    (ContinuousLinearMap.pi Ψ₁).prod (π.comp ((A : Space n →L[ℂ] Space n).restrictScalars ℝ))
  have hΨ : ∀ w, Ψ w = (Fin.append (fun i => fderiv ℝ (φ i) x w) (q w), π (A w)) := by
    intro w
    refine Prod.ext ?_ rfl
    ext i
    change Ψ₁ i w = _
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Ψ₁, Fin.append_left]
    · simp only [Ψ₁, Fin.append_right]
      rfl
  have hFd : HasFDerivAt F Ψ x := by
    rw [hF]
    refine HasFDerivAt.prodMk (hasFDerivAt_pi.2 fun i => ?_) (π.hasFDerivAt.comp x hAR)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Ψ₁, Fin.append_left]
      exact ((hφ i).differentiableAt one_ne_zero).hasFDerivAt
    · simp only [Ψ₁, Fin.append_right]
      refine (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) j).hasFDerivAt.comp x ?_
      exact q.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
  have hΨb : Function.Bijective (Ψ : Space n →ₗ[ℝ] (Fin (m + s) → ℝ) × (Fin c → ℝ)) := by
    have h1 : ((Ψ : Space n →ₗ[ℝ] (Fin (m + s) → ℝ) × (Fin c → ℝ)) : Space n → _) =
      fun w => (Fin.append (fun i => fderiv ℝ (φ i) x w) (q w), π (A w)) := funext hΨ
    rw [h1]
    exact hbij
  let χ' : Space n ≃L[ℝ] (Fin (m + s) → ℝ) × (Fin c → ℝ) :=
    (LinearEquiv.ofBijective (Ψ : Space n →ₗ[ℝ] (Fin (m + s) → ℝ) × (Fin c → ℝ))
      hΨb).toContinuousLinearEquiv
  have hχ' : (χ' : Space n →L[ℝ] (Fin (m + s) → ℝ) × (Fin c → ℝ)) = Ψ :=
    ContinuousLinearMap.ext fun w => rfl
  have hst : HasStrictFDerivAt F (χ' : Space n →L[ℝ] (Fin (m + s) → ℝ) × (Fin c → ℝ)) x := by
    rw [hχ']
    exact (hFC x hxU hφ).hasStrictFDerivAt' hFd one_ne_zero
  have hnb : ∀ᶠ z in 𝓝 x, z ∈ U ∧ ∀ i, ContDiffAt ℝ 1 (φ i) z :=
    Filter.Eventually.and (hU.mem_nhds hxU)
      (eventually_all.2 fun i => (hφ i).eventually (by simp))
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 hnb
  have hsrc : ∀ z ∈ ((hst.toOpenPartialHomeomorph F).restrOpen W hWo).source, z ∈ W := by
    intro z hz
    rw [OpenPartialHomeomorph.restrOpen_source] at hz
    exact hz.2
  have hcoe : ⇑((hst.toOpenPartialHomeomorph F).restrOpen W hWo) = F := by
    rw [OpenPartialHomeomorph.coe_restrOpen, HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  refine ⟨m + s, c, Nat.le_add_right m s, (hst.toOpenPartialHomeomorph F).restrOpen W hWo, χ',
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hst.mem_toOpenPartialHomeomorph_source, hxW⟩
  · rw [hcoe, hF]
    refine Prod.ext ?_ ((hπ _).2 ((hTL x hxU).1 hx))
    ext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [hφ0]
    · simp
  · intro z hz
    rw [hcoe]
    exact hFC z (hW (hsrc z hz)).1 (hW (hsrc z hz)).2
  · rw [hcoe]
    exact hst
  · intro z hz i
    rw [hcoe, hF]
    exact Fin.append_left (fun i => φ i z) (q (z - x)) i
  · intro z hz
    rw [hcoe, hF]
    exact (hTL z (hW (hsrc z hz)).1).trans (hπ _).symm

theorem exists_tube {n m : ℕ} (P : Set (Set (Space n))) (hP : P.Finite)
    (hS : ∀ S ∈ P, Stratum S)
    (hfr : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → (closure S ∩ T).Nonempty → T ⊆ closure S ∧ WhitneyB S T)
    (hdis : P.Pairwise Disjoint)
    {T : Set (Space n)} (hT : T ∈ P) {x : Space n} (hx : x ∈ T)
    (φ : Fin m → Space n → ℝ) (hφ : ∀ i, ContDiffAt ℝ 1 (φ i) x) (hφ0 : ∀ i, φ i x = 0)
    (hind : Indep T x φ) :
    ∃ (d c : ℕ) (hmd : m ≤ d)
      (χ : OpenPartialHomeomorph (Space n) ((Fin d → ℝ) × (Fin c → ℝ))),
      x ∈ χ.source ∧ χ x = 0 ∧ (∀ z ∈ χ.source, ContDiffAt ℝ 1 χ z) ∧
      (∀ z ∈ χ.source, ∀ i : Fin m, (χ z).1 (Fin.castLE hmd i) = φ i z) ∧
      (∀ z ∈ χ.source, z ∈ T ↔ (χ z).2 = 0) ∧
      ∀ S ∈ P, S ≠ T → ∀ z ∈ S ∩ χ.source,
        Indep S z (Fin.snoc (α := fun _ => Space n → ℝ) (fun i z => (χ z).1 i)
          (fun z => ∑ j, (χ z).2 j ^ 2)) := by
  obtain ⟨d, c, hmd, χ, χ', hxs, hx0, hC, hst, hφχ, hTχ⟩ :=
    exists_chart (hS T hT) hx φ hφ hφ0 hind
  have hall : ∀ᶠ z in 𝓝 x, ∀ S ∈ P, S ≠ T → z ∈ S →
      Indep S z (Fin.snoc (α := fun _ => Space n → ℝ) (fun i z => (χ z).1 i)
        (fun z => ∑ j, (χ z).2 j ^ 2)) := by
    refine (eventually_all_finite hP).2 fun S hSP => ?_
    by_cases hST : S = T
    · exact Eventually.of_forall fun z h => absurd hST h
    by_cases hcl : x ∈ closure S
    · have h1 := indep_near hx (hfr S hSP T hT hST ⟨x, hcl, hx⟩).2 (hdis hSP hT hST) χ hxs hx0
        (hC x hxs) χ' hst hTχ
      filter_upwards [eventually_nhdsWithin_iff.1 h1] with z hz _ hzS
      exact hz hzS
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with z hz _ hzS
      exact absurd (subset_closure hzS) hz
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 hall
  have hsrc : (χ.restrOpen W hWo).source = χ.source ∩ W := χ.restrOpen_source W hWo
  refine ⟨d, c, hmd, χ.restrOpen W hWo, hsrc ▸ ⟨hxs, hxW⟩, hx0, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hsrc] at hz
    exact hC z hz.1
  · intro z hz i
    rw [hsrc] at hz
    exact hφχ z hz.1 i
  · intro z hz
    rw [hsrc] at hz
    exact hTχ z hz.1
  · intro S hSP hST z hz
    rw [hsrc] at hz
    exact hW hz.2.2 S hSP hST hz.1

/-- A complex of soft sheaves on `M`, presented by its groups of global sections;
`N i z` is the subgroup of sections that vanish near `z`. -/
structure Sys (M : Type) [TopologicalSpace M] where
  G : ℤ → Type
  [grp : ∀ i, AddCommGroup (G i)]
  d : ∀ i, G i →+ G (i+1)
  dd : ∀ i (s : G i), d (i+1) (d i s) = 0
  bdd : ∃ b : ℤ, ∀ i, i < b → ∀ s : G i, s = 0
  N : ∀ i, M → AddSubgroup (G i)
  open_N : ∀ i (s : G i), IsOpen {z | s ∈ N i z}
  d_N : ∀ i z (s : G i), s ∈ N i z → d i s ∈ N (i+1) z

instance Sys.instGrp {M : Type} [TopologicalSpace M] (A : Sys M) (i : ℤ) : AddCommGroup (A.G i) := A.grp i

namespace Sys
variable {M : Type} [TopologicalSpace M] (A : Sys M)

/-- Gluing along compact sets. -/
def Soft : Prop := ∀ i (C₁ C₂ : Set M), IsCompact C₁ → IsCompact C₂ → ∀ s₁ s₂ : A.G i,
  (∀ z ∈ C₁ ∩ C₂, s₁ - s₂ ∈ A.N i z) →
  ∃ r, (∀ z ∈ C₁, r - s₁ ∈ A.N i z) ∧ ∀ z ∈ C₂, r - s₂ ∈ A.N i z

/-- Gluing of arbitrary families over open sets. -/
def Flab : Prop := ∀ i (ι : Type) (W : ι → Set M) (s : ι → A.G i), (∀ a, IsOpen (W a)) →
  (∀ a b, ∀ z ∈ W a ∩ W b, s a - s b ∈ A.N i z) → ∃ r, ∀ a, ∀ z ∈ W a, r - s a ∈ A.N i z

/-- `s` is a coboundary near `z`. -/
def Bd {i : ℤ} (z : M) (s : A.G (i+1)) : Prop := ∃ σ : A.G i, s - A.d i σ ∈ A.N (i+1) z

/-- The stalk at `z` is exact. -/
def ExAt (z : M) : Prop := ∀ i (s : A.G (i+1)), A.d (i+1) s ∈ A.N (i+1+1) z → A.Bd z s

/-- Relative exactness of the pair `(Q, O)`. -/
def ExPair (Q O : Set M) : Prop := ∀ i (s : A.G (i+1)), (∀ z ∈ O, s ∈ A.N (i+1) z) →
  (∀ z ∈ Q, A.d (i+1) s ∈ A.N (i+1+1) z) →
  ∃ σ : A.G i, (∀ z ∈ O, σ ∈ A.N i z) ∧ ∀ z ∈ Q, s - A.d i σ ∈ A.N (i+1) z

/-- Relative exactness of the pair `(Q, O)` at the point `z`. -/
def ExRel (Q O : Set M) (z : M) : Prop := ∀ i (s : A.G (i+1)),
  (∀ᶠ z' in 𝓝 z, z' ∈ O → s ∈ A.N (i+1) z') →
  (∀ᶠ z' in 𝓝 z, z' ∈ Q → A.d (i+1) s ∈ A.N (i+1+1) z') →
  ∃ σ : A.G i, (∀ᶠ z' in 𝓝 z, z' ∈ O → σ ∈ A.N i z') ∧
    ∀ᶠ z' in 𝓝 z, z' ∈ Q → s - A.d i σ ∈ A.N (i+1) z'

variable {A}

theorem ExRel.congr {Q O Q' O' : Set M} {z : M} (h : A.ExRel Q O z)
    (hQ : ∀ᶠ z' in 𝓝 z, z' ∈ Q ↔ z' ∈ Q') (hO : ∀ᶠ z' in 𝓝 z, z' ∈ O ↔ z' ∈ O') :
    A.ExRel Q' O' z := by
  intro i s h1 h2
  obtain ⟨σ, h3, h4⟩ := h i s (by filter_upwards [h1, hO] with y a b c using a (b.1 c))
    (by filter_upwards [h2, hQ] with y a b c using a (b.1 c))
  exact ⟨σ, by filter_upwards [h3, hO] with y a b c using a (b.2 c),
    by filter_upwards [h4, hQ] with y a b c using a (b.2 c)⟩

theorem ExPair.trans {Q O O' : Set M} (h1 : A.ExPair Q O) (h2 : A.ExPair O O') (hOQ : O ⊆ Q)
    (hO : O' ⊆ O) : A.ExPair Q O' := by
  intro i s hs hc
  obtain ⟨σ, h3, h4⟩ := h2 i s hs fun z hz => hc z (hOQ hz)
  obtain ⟨τ, h5, h6⟩ := h1 i (s - A.d i σ) h4 (fun z hz => by
    simpa [A.dd] using hc z hz)
  refine ⟨σ + τ, fun z hz => (A.N i z).add_mem (h3 z hz) (h5 z (hO hz)), fun z hz => ?_⟩
  simpa [sub_sub] using h6 z hz

theorem ExPair.cancel {Q O O' : Set M} (h1 : A.ExPair Q O') (h2 : A.ExPair O O') (hOQ : O ⊆ Q)
    (hO : O' ⊆ O) : A.ExPair Q O := by
  intro i s hs hc
  obtain ⟨σ, h3, h4⟩ := h1 i s (fun z hz => hs z (hO hz)) hc
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
  obtain ⟨τ, h5, h6⟩ := h2 j σ h3 (fun z hz => by
    have := (A.N _ z).sub_mem (hs z hz) (h4 z (hOQ hz))
    simpa using this)
  exact ⟨σ - A.d j τ, h6, fun z hz => by simpa [A.dd] using h4 z hz⟩

theorem Flab.glue2 (hA : A.Flab) {i : ℤ} {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (s t : A.G i) (h : ∀ z ∈ U ∩ V, s - t ∈ A.N i z) :
    ∃ r, (∀ z ∈ U, r - s ∈ A.N i z) ∧ ∀ z ∈ V, r - t ∈ A.N i z := by
  obtain ⟨r, hr⟩ := hA i Bool (fun a => if a then U else V) (fun a => if a then s else t)
    (by rintro (_ | _) <;> simpa) (by
      rintro (_ | _) (_ | _) z ⟨h1, h2⟩
      · simp [(A.N i z).zero_mem]
      · have := (A.N i z).neg_mem (h z ⟨by simpa using h2, by simpa using h1⟩)
        simpa using this
      · simpa using h z ⟨by simpa using h1, by simpa using h2⟩
      · simp [(A.N i z).zero_mem])
  exact ⟨r, fun z hz => by simpa using hr true z (by simpa using hz),
    fun z hz => by simpa using hr false z (by simpa using hz)⟩

theorem Flab.soft [T2Space M] (hA : A.Flab) : A.Soft := by
  intro i C₁ C₂ h₁ h₂ s₁ s₂ h
  obtain ⟨G₁, G₂, hG₁, hG₂, hC₁, hC₂, hG⟩ := SeparatedNhds.of_isCompact_isCompact
    (h₁.diff (A.open_N i (s₁ - s₂))) h₂
    (Set.disjoint_left.2 fun z hz hz' => hz.2 (h z ⟨hz.1, hz'⟩))
  obtain ⟨r, h3, h4⟩ := hA.glue2 (hG₁.union (A.open_N i (s₁ - s₂))) hG₂ s₁ s₂ (by
    rintro z ⟨h5 | h5, h6⟩
    · exact (Set.disjoint_left.1 hG h5 h6).elim
    · exact h5)
  refine ⟨r, fun z hz => h3 z ?_, fun z hz => h4 z (hC₂ hz)⟩
  by_cases h5 : z ∈ {z | s₁ - s₂ ∈ A.N i z}
  · exact Or.inr h5
  · exact Or.inl (hC₁ ⟨hz, h5⟩)

theorem Bd.nhds {i : ℤ} {z : M} {s : A.G (i+1)} (h : A.Bd z s) : ∀ᶠ z' in 𝓝 z, A.Bd z' s := by
  obtain ⟨σ, hσ⟩ := h
  exact Filter.eventually_of_mem ((A.open_N _ _).mem_nhds hσ) fun z' hz' => ⟨σ, hz'⟩

/-- Pointwise exactness on a compact set gives exactness near the compact set. -/
theorem exact_compact [T3Space M] (hA : A.Soft) {C : Set M} (hex : ∀ z ∈ C, A.ExAt z) (i : ℤ) :
    ∀ C' ⊆ C, IsCompact C' → ∀ s : A.G (i+1), (∀ z ∈ C', A.d (i+1) s ∈ A.N _ z) →
      ∃ σ : A.G i, ∀ z ∈ C', s - A.d i σ ∈ A.N _ z := by
  obtain ⟨b, hb⟩ := A.bdd
  have key : ∀ n : ℕ, ∀ i : ℤ, i < b - 1 + n → ∀ C' ⊆ C, IsCompact C' → ∀ s : A.G (i+1),
      (∀ z ∈ C', A.d (i+1) s ∈ A.N _ z) → ∃ σ : A.G i, ∀ z ∈ C', s - A.d i σ ∈ A.N _ z := by
    intro n
    induction n with
    | zero =>
      intro i hi C' _ _ s _
      refine ⟨0, fun z _ => ?_⟩
      rw [hb (i+1) (by push_cast at hi; omega) (s - A.d i 0)]
      exact (A.N _ z).zero_mem
    | succ n ih =>
      intro i' hi C' hC'C hC' s hs
      obtain ⟨j, rfl⟩ : ∃ j, i' = j + 1 := ⟨i' - 1, by ring⟩
      have ihj := ih j (by push_cast at hi; omega)
      have hp : ∃ σ : A.G (j+1), ∀ z ∈ closure C' ∩ C', s - A.d (j+1) σ ∈ A.N _ z := by
        refine hC'.induction_on (p := fun S => ∃ σ : A.G (j+1), ∀ z ∈ closure S ∩ C',
          s - A.d (j+1) σ ∈ A.N _ z) ⟨0, by simp⟩ ?_ ?_ ?_
        · rintro S S' hSS ⟨σ, hσ⟩
          exact ⟨σ, fun z hz => hσ z ⟨closure_mono hSS hz.1, hz.2⟩⟩
        · rintro S₁ S₂ ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩
          have hC₁ : IsCompact (closure S₁ ∩ C') := hC'.inter_left isClosed_closure
          have hC₂ : IsCompact (closure S₂ ∩ C') := hC'.inter_left isClosed_closure
          obtain ⟨θ, hθ⟩ := ihj _ (fun z hz => hC'C hz.1.2) (hC₁.inter hC₂) (σ₁ - σ₂) (by
            rintro z ⟨hz1, hz2⟩
            have := (A.N _ z).sub_mem (h₂ z hz2) (h₁ z hz1)
            simpa using this)
          obtain ⟨r, hr₁, hr₂⟩ := hA _ _ _ hC₁ hC₂ σ₁ (σ₂ + A.d j θ) (by
            intro z hz
            simpa [sub_sub] using hθ z hz)
          refine ⟨r, ?_⟩
          rw [closure_union, union_inter_distrib_right]
          rintro z (hz | hz)
          · have := (A.N _ z).sub_mem (h₁ z hz) (A.d_N _ z _ (hr₁ z hz))
            simpa using this
          · have := (A.N _ z).sub_mem (h₂ z hz) (A.d_N _ z _ (hr₂ z hz))
            simpa [A.dd] using this
        · intro z hz
          obtain ⟨σ, hσ⟩ := hex z (hC'C hz) (j+1) s (hs z hz)
          obtain ⟨T, hT, hTc, hTN⟩ := exists_mem_nhds_isClosed_subset
            ((A.open_N _ (s - A.d (j+1) σ)).mem_nhds hσ)
          refine ⟨T, mem_nhdsWithin_of_mem_nhds hT, σ, fun z' hz' => hTN ?_⟩
          rw [hTc.closure_eq] at hz'
          exact hz'.1
      obtain ⟨σ, hσ⟩ := hp
      exact ⟨σ, fun z hz => hσ z ⟨subset_closure hz, hz⟩⟩
  exact key (i - (b - 1)).toNat.succ i (by push_cast; omega)

/-- Pointwise exactness on an open set gives exactness of sections, for flabby complexes. -/
theorem exact_open (hA : A.Flab) {Ω : Set M} (hex : ∀ z ∈ Ω, A.ExAt z) (i : ℤ) :
    ∀ Ω' ⊆ Ω, IsOpen Ω' → ∀ s : A.G (i+1), (∀ z ∈ Ω', A.d (i+1) s ∈ A.N _ z) →
      ∃ σ : A.G i, ∀ z ∈ Ω', s - A.d i σ ∈ A.N _ z := by
  obtain ⟨b, hb⟩ := A.bdd
  have key : ∀ n : ℕ, ∀ i : ℤ, i < b - 1 + n → ∀ Ω' ⊆ Ω, IsOpen Ω' → ∀ s : A.G (i+1),
      (∀ z ∈ Ω', A.d (i+1) s ∈ A.N _ z) → ∃ σ : A.G i, ∀ z ∈ Ω', s - A.d i σ ∈ A.N _ z := by
    intro n
    induction n with
    | zero =>
      intro i hi C' _ _ s _
      refine ⟨0, fun z _ => ?_⟩
      rw [hb (i+1) (by push_cast at hi; omega) (s - A.d i 0)]
      exact (A.N _ z).zero_mem
    | succ n ih =>
      intro i' hi Ω' hΩ' hop s hs
      obtain ⟨j, rfl⟩ : ∃ j, i' = j + 1 := ⟨i' - 1, by ring⟩
      have ihj := ih j (by push_cast at hi; omega)
      let P : Type := {p : Set M × A.G (j+1) // IsOpen p.1 ∧ p.1 ⊆ Ω' ∧
        ∀ z ∈ p.1, s - A.d (j+1) p.2 ∈ A.N _ z}
      let r : P → P → Prop := fun p p' => p.1.1 ⊆ p'.1.1 ∧
        ∀ z ∈ p.1.1, p'.1.2 - p.1.2 ∈ A.N _ z
      obtain ⟨m, hm⟩ : ∃ m : P, ∀ p, r m p → r p m := by
        refine exists_maximal_of_chains_bounded (r := r) ?_ ?_
        · intro c hc
          obtain ⟨t, ht⟩ := hA (j+1) c (fun p => p.1.1.1) (fun p => p.1.1.2)
            (fun p => p.1.2.1) (by
              rintro p p' z ⟨h1, h2⟩
              by_cases hpp : p.1 = p'.1
              · rw [hpp]; simp [(A.N _ z).zero_mem]
              rcases hc p.2 p'.2 hpp with h | h
              · have := (A.N _ z).neg_mem (h.2 z h1)
                simpa using this
              · exact h.2 z h2)
          refine ⟨⟨(⋃ p : c, p.1.1.1, t), isOpen_iUnion fun p => p.1.2.1,
            iUnion_subset fun p => p.1.2.2.1, ?_⟩, fun p hp =>
              ⟨subset_iUnion (fun p : c => p.1.1.1) ⟨p, hp⟩, ht ⟨p, hp⟩⟩⟩
          intro z hz
          obtain ⟨p, hp⟩ := mem_iUnion.1 hz
          have := (A.N _ z).sub_mem (p.1.2.2.2 z hp) (A.d_N _ z _ (ht p z hp))
          simpa using this
        · rintro p₁ p₂ p₃ ⟨h1, h2⟩ ⟨h3, h4⟩
          refine ⟨h1.trans h3, fun z hz => ?_⟩
          have := (A.N _ z).add_mem (h4 z (h1 hz)) (h2 z hz)
          simpa using this
      obtain ⟨⟨W, σ⟩, hW, hWΩ, hσ⟩ := m
      simp only at hW hWΩ hσ
      by_cases hWe : Ω' ⊆ W
      · exact ⟨σ, fun z hz => hσ z (hWe hz)⟩
      exfalso
      obtain ⟨z, hz, hzW⟩ := Set.not_subset.1 hWe
      obtain ⟨σ', hσ'⟩ := hex z (hΩ' hz) (j+1) s (hs z hz)
      have hU : IsOpen ({z | s - A.d (j+1) σ' ∈ A.N _ z} ∩ Ω') := (A.open_N _ _).inter hop
      obtain ⟨θ, hθ⟩ := ihj (W ∩ ({z | s - A.d (j+1) σ' ∈ A.N _ z} ∩ Ω'))
        (fun y hy => hΩ' hy.2.2) (hW.inter hU) (σ - σ') (by
          rintro y ⟨hy1, hy2, -⟩
          have := (A.N _ y).sub_mem hy2 (hσ y hy1)
          simpa using this)
      obtain ⟨t, ht1, ht2⟩ := hA.glue2 hW hU σ (σ' + A.d j θ) (by
        intro y hy
        simpa [sub_sub] using hθ y hy)
      have := (hm ⟨(W ∪ ({z | s - A.d (j+1) σ' ∈ A.N _ z} ∩ Ω'), t), hW.union hU,
        union_subset hWΩ inter_subset_right, by
          rintro y (hy | hy)
          · have := (A.N _ y).sub_mem (hσ y hy) (A.d_N _ y _ (ht1 y hy))
            simpa using this
          · have := (A.N _ y).sub_mem hy.1 (A.d_N _ y _ (ht2 y hy))
            simpa [A.dd] using this⟩ ⟨subset_union_left, ht1⟩).1
      exact hzW (this (Or.inr ⟨hσ', hz⟩))
  exact key (i - (b - 1)).toNat.succ i (by push_cast; omega)

/-- Countable exhaustion. -/
theorem exhaust (hA : A.Flab) {K : ℕ → Set M} (hK : ∀ n, K n ⊆ interior (K (n+1))) {i : ℤ}
    (s : A.G (i+1)) (h1 : ∀ n, ∃ σ : A.G i, ∀ z ∈ K n, s - A.d i σ ∈ A.N _ z)
    (h2 : ∀ n (σ : A.G i), (∀ z ∈ K n, A.d i σ ∈ A.N _ z) →
      ∃ σ' : A.G i, (∀ z ∈ ⋃ m, K m, A.d i σ' ∈ A.N _ z) ∧ ∀ z ∈ K n, σ - σ' ∈ A.N _ z) :
    ∃ σ : A.G i, ∀ z ∈ ⋃ n, K n, s - A.d i σ ∈ A.N _ z := by
  have hmono : ∀ n, K n ⊆ K (n+1) := fun n => (hK n).trans interior_subset
  let P : ℕ → Type := fun n => {σ : A.G i // ∀ z ∈ K n, s - A.d i σ ∈ A.N _ z}
  have step : ∀ n (σ : P n), ∃ σ' : P (n+1), ∀ z ∈ K n, σ'.1 - σ.1 ∈ A.N _ z := by
    intro n σ
    obtain ⟨τ, hτ⟩ := h1 (n+1)
    obtain ⟨σ', h3, h4⟩ := h2 n (τ - σ.1) (fun z hz => by
      have := (A.N _ z).sub_mem (σ.2 z hz) (hτ z (hmono n hz))
      simpa using this)
    refine ⟨⟨τ - σ', fun z hz => ?_⟩, fun z hz => ?_⟩
    · have := (A.N _ z).add_mem (hτ z hz) (h3 z (mem_iUnion.2 ⟨_, hz⟩))
      have h : s - A.d i (τ - σ') = s - A.d i τ + A.d i σ' := by rw [map_sub]; abel
      rw [h]; exact this
    · have h : τ - σ' - σ.1 = τ - σ.1 - σ' := by abel
      rw [h]; exact h4 z hz
  choose f hf using step
  let g : ∀ n, P n := fun n => Nat.rec ⟨_, (h1 0).choose_spec⟩ (fun n σ => f n σ) n
  have hg : ∀ n, ∀ z ∈ K n, (g (n+1)).1 - (g n).1 ∈ A.N _ z := fun n => hf n (g n)
  have hKm : ∀ n m, n ≤ m → K n ⊆ K m := fun n m h => monotone_nat_of_le_succ hmono h
  have hg' : ∀ n k, ∀ z ∈ K n, (g (n+k)).1 - (g n).1 ∈ A.N _ z := by
    intro n k
    induction k with
    | zero => intro z _; simp [(A.N _ z).zero_mem]
    | succ k ih =>
      intro z hz
      have := (A.N _ z).add_mem (hg (n+k) z (hKm n _ (by omega) hz)) (ih z hz)
      rw [sub_add_sub_cancel] at this
      exact this
  obtain ⟨r, hr⟩ := hA i ℕ (fun n => interior (K n)) (fun n => (g n).1)
    (fun n => isOpen_interior) (by
      intro a b z hz
      rcases le_total a b with h | h
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
        have := (A.N _ z).neg_mem (hg' a k z (interior_subset hz.1))
        simpa using this
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
        exact hg' b k z (interior_subset hz.2))
  refine ⟨r, fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hz
  have h3 := hr (n+1) z (hK n hn)
  have := (A.N _ z).sub_mem ((g (n+1)).2 z (hmono n hn)) (A.d_N _ z _ h3)
  simpa using this

end Sys

section Extra
variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']

/-- Restriction of germs along a continuous map. -/
def Sys.pull (A : Sys M) (e : M' → M) (he : Continuous e) : Sys M' where
  G := A.G
  d := A.d
  dd := A.dd
  bdd := A.bdd
  N i z := A.N i (e z)
  open_N i s := (A.open_N i s).preimage he
  d_N i z s h := A.d_N i (e z) s h

theorem Sys.pull_soft {A : Sys M} (hA : A.Soft) (e : M' → M) (he : Continuous e)
    (hinj : Function.Injective e) : (A.pull e he).Soft := by
  intro i C₁ C₂ h₁ h₂ s₁ s₂ h
  obtain ⟨r, h3, h4⟩ := hA i (e '' C₁) (e '' C₂) (h₁.image he) (h₂.image he) s₁ s₂ (by
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    exact h x ⟨hx, hinj hxy ▸ hy⟩)
  exact ⟨r, fun z hz => h3 _ ⟨z, hz, rfl⟩, fun z hz => h4 _ ⟨z, hz, rfl⟩⟩

/-- `E i` consists of cocycles near `R` that represent every stalk cohomology class at the points
of `R`, and whose triviality does not depend on the point: the cohomology is constant on `R`. -/
structure Sys.Frame (A : Sys M) (R : Set M) (E : ∀ i, AddSubgroup (A.G (i+1))) : Prop where
  closed : ∀ i, ∀ e ∈ E i, ∀ z ∈ R, A.d (i+1) e ∈ A.N _ z
  surj : ∀ i, ∀ z ∈ R, ∀ s : A.G (i+1), A.d (i+1) s ∈ A.N _ z → ∃ e ∈ E i, A.Bd z (s - e)
  inj : ∀ i, ∀ e ∈ E i, ∀ z ∈ R, A.Bd z e → ∀ z' ∈ R, A.Bd z' e

theorem Sys.Frame.mono_box {M : Type} [TopologicalSpace M] {A : Sys M} {R R' : Set M}
    {E : ∀ i, AddSubgroup (A.G (i+1))} (hE : A.Frame R E) (h : R' ⊆ R) : A.Frame R' E :=
  ⟨fun i e he z hz => hE.closed i e he z (h hz), fun i z hz => hE.surj i z (h hz),
    fun i e he z hz hb z' hz' => hE.inj i e he z (h hz) hb z' (h hz')⟩

/-- On a connected set, a cocycle that is a coboundary at one point is one at every point. -/
theorem Sys.Frame.bd_all {M : Type} [TopologicalSpace M] {A : Sys M} {R : Set M}
    {E : ∀ i, AddSubgroup (A.G (i+1))} (hE : A.Frame R E) (hR : IsPreconnected R) {i : ℤ}
    (s : A.G (i+1)) (hs : ∀ z ∈ R, A.d (i+1) s ∈ A.N _ z) {z₀ : M} (hz₀ : z₀ ∈ R)
    (h₀ : A.Bd z₀ s) : ∀ z ∈ R, A.Bd z s := by
  have hsub : ∀ {z : M} {s t : A.G (i+1)}, A.Bd z s → A.Bd z (s - t) → A.Bd z t := by
    rintro z s t ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ - τ, ?_⟩
    have h : t - A.d i (σ - τ) = (s - A.d i σ) - (s - t - A.d i τ) := by rw [map_sub]; abel
    rw [h]; exact (A.N _ z).sub_mem hσ hτ
  have hadd : ∀ {z : M} {s t : A.G (i+1)}, A.Bd z t → A.Bd z (s - t) → A.Bd z s := by
    rintro z s t ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ + τ, ?_⟩
    have h : s - A.d i (σ + τ) = (t - A.d i σ) + (s - t - A.d i τ) := by rw [map_add]; abel
    rw [h]; exact (A.N _ z).add_mem hσ hτ
  rcases isPreconnected_iff_subset_of_disjoint.1 hR {z | A.Bd z s}
    {z | ∃ e ∈ E i, (∀ y ∈ R, ¬ A.Bd y e) ∧ A.Bd z (s - e)}
    (isOpen_iff_eventually.2 fun z hz => Sys.Bd.nhds hz)
    (isOpen_iff_eventually.2 fun z hz => by
      obtain ⟨e, he, h1, h2⟩ := hz
      filter_upwards [Sys.Bd.nhds h2] with y hy using ⟨e, he, h1, hy⟩)
    (fun z hz => by
      obtain ⟨e, he, h1⟩ := hE.surj i z hz s (hs z hz)
      by_cases h2 : A.Bd z e
      · exact Or.inl (hadd h2 h1)
      · exact Or.inr ⟨e, he, fun y hy h3 => h2 (hE.inj i e he y hy h3 z hz), h1⟩)
    (by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hz, h1, e, he, h2, h3⟩
      exact h2 z hz (hsub h1 h3)) with h | h
  · exact h
  · obtain ⟨e, he, h1, h2⟩ := h hz₀
    exact absurd (hsub h₀ h2) (h1 z₀ hz₀)

/-- Gluing primitives along an interval. -/
theorem Sys.glue_Icc {B : Sys ℝ} (hB : B.Soft) {a b : ℝ} (hab : a ≤ b)
    {E : ∀ i, AddSubgroup (B.G (i+1))} (hE : B.Frame (Icc a b) E) {i : ℤ} (s : B.G (i+1))
    (hs : ∀ u ∈ Icc a b, B.Bd u s) :
    ∃ σ : B.G i, ∀ u ∈ Icc a b, s - B.d i σ ∈ B.N _ u := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun σ : B.G (j+1) => {x : Icc a b | s - B.d (j+1) σ ∈ B.N _ (x : ℝ)})
    (fun σ => (B.open_N _ _).preimage continuous_subtype_val)
    (fun x _ => by
      obtain ⟨σ, hσ⟩ := hs x x.2
      exact mem_iUnion.2 ⟨σ, hσ⟩)
  have key : ∀ n, ∃ σ : B.G (j+1), ∀ u ∈ Icc a (t n : ℝ), s - B.d (j+1) σ ∈ B.N _ u := by
    intro n
    induction n with
    | zero =>
      obtain ⟨σ, hσ⟩ := hs a ⟨le_rfl, hab⟩
      refine ⟨σ, fun u hu => ?_⟩
      rw [ht0] at hu
      obtain rfl : u = a := le_antisymm hu.2 hu.1
      exact hσ
    | succ n ih =>
      obtain ⟨σ, hσ⟩ := ih
      obtain ⟨τ, hτ⟩ := ht n
      have hτ' : ∀ u ∈ Icc (t n : ℝ) (t (n+1) : ℝ), s - B.d (j+1) τ ∈ B.N _ u := by
        intro u hu
        have hu' : (⟨u, (t n).2.1.trans hu.1, hu.2.trans (t (n+1)).2.2⟩ : Icc a b) ∈
            Icc (t n) (t (n+1)) := ⟨hu.1, hu.2⟩
        exact hτ hu'
      have htn : (t n : ℝ) ∈ Icc a (t n : ℝ) := ⟨(t n).2.1, le_rfl⟩
      have htn' : (t n : ℝ) ∈ Icc (t n : ℝ) (t (n+1) : ℝ) := ⟨le_rfl, htm n.le_succ⟩
      obtain ⟨e, he, θ, hθ⟩ := hE.surj j (t n) (t n).2 (σ - τ) (by
        have := (B.N _ (t n : ℝ)).sub_mem (hτ' _ htn') (hσ _ htn)
        simpa using this)
      obtain ⟨r, hr₁, hr₂⟩ := hB _ (Icc a (t n : ℝ)) (Icc (t n : ℝ) (t (n+1) : ℝ))
        isCompact_Icc isCompact_Icc σ (τ + e + B.d j θ) (by
          rintro z ⟨h1, h2⟩
          obtain rfl : z = t n := le_antisymm h1.2 h2.1
          have h : σ - (τ + e + B.d j θ) = σ - τ - e - B.d j θ := by abel
          rw [h]; exact hθ)
      refine ⟨r, fun u hu => ?_⟩
      rcases le_total u (t n) with h | h
      · have := (B.N _ u).sub_mem (hσ u ⟨hu.1, h⟩) (B.d_N _ u _ (hr₁ u ⟨hu.1, h⟩))
        simpa using this
      · have h3 := (B.N _ u).sub_mem (hτ' u ⟨h, hu.2⟩) (B.d_N _ u _ (hr₂ u ⟨h, hu.2⟩))
        have h4 := (B.N _ u).sub_mem h3
          (hE.closed j e he u ⟨hu.1, hu.2.trans (t (n+1)).2.2⟩)
        have h5 : s - B.d (j+1) r = s - B.d (j+1) τ -
            B.d (j+1) (r - (τ + e + B.d j θ)) - B.d (j+1) e := by
          simp only [map_sub, map_add, B.dd]; abel
        rw [h5]; exact h4
  obtain ⟨σ, hσ⟩ := key m
  rw [hm m le_rfl] at hσ
  exact ⟨σ, hσ⟩

/-- The two claims of `box_compact` over a set `K`. -/
def Sys.Comp {M : Type} [TopologicalSpace M] (A : Sys M) (E : ∀ i, AddSubgroup (A.G (i+1)))
    (K : Set M) : Prop :=
  ∀ i, (∀ s : A.G (i+1), (∀ z ∈ K, A.d (i+1) s ∈ A.N _ z) →
      ∃ e ∈ E i, ∃ σ : A.G i, ∀ z ∈ K, s - e - A.d i σ ∈ A.N _ z) ∧
    ∀ e ∈ E i, (∃ z ∈ K, A.Bd z e) → ∃ σ : A.G i, ∀ z ∈ K, e - A.d i σ ∈ A.N _ z

theorem Sys.comp_Icc {B : Sys ℝ} (hB : B.Soft) {a b : ℝ} (hab : a ≤ b)
    {E : ∀ i, AddSubgroup (B.G (i+1))} (hE : B.Frame (Icc a b) E) : B.Comp E (Icc a b) := by
  intro i
  constructor
  · intro s hs
    obtain ⟨e, he, h1⟩ := hE.surj i a ⟨le_rfl, hab⟩ s (hs a ⟨le_rfl, hab⟩)
    exact ⟨e, he, Sys.glue_Icc hB hab hE (s - e) (hE.bd_all isPreconnected_Icc (s - e)
      (fun z hz => by
        rw [map_sub]; exact (B.N _ z).sub_mem (hs z hz) (hE.closed i e he z hz))
      ⟨le_rfl, hab⟩ h1)⟩
  · rintro e he ⟨z, hz, h⟩
    exact Sys.glue_Icc hB hab hE e (hE.inj i e he z hz h)

/-- Germs along the fibres of `π` in the compact set `K`. -/
def Sys.fib {M : Type} [TopologicalSpace M] (A : Sys M) {K : Set M} (hK : IsCompact K)
    {π : M → ℝ} (hπ : Continuous π) : Sys ℝ where
  G := A.G
  d := A.d
  dd := A.dd
  bdd := A.bdd
  N i u :=
    { carrier := {s | ∀ z ∈ K, π z = u → s ∈ A.N i z}
      add_mem' := fun h h' z hz hu => (A.N i z).add_mem (h z hz hu) (h' z hz hu)
      zero_mem' := fun z _ _ => (A.N i z).zero_mem
      neg_mem' := fun h z hz hu => (A.N i z).neg_mem (h z hz hu) }
  open_N i s := by
    have h : {u | ∀ z ∈ K, π z = u → s ∈ A.N i z} = (π '' (K \ {z | s ∈ A.N i z}))ᶜ := by
      ext u
      constructor
      · rintro h ⟨z, hz, hzu⟩
        exact hz.2 (h z hz.1 hzu)
      · intro h z hz hzu
        by_contra h'
        exact h ⟨z, ⟨hz, h'⟩, hzu⟩
    change IsOpen {u | ∀ z ∈ K, π z = u → s ∈ A.N i z}
    rw [h]
    exact ((hK.diff (A.open_N i s)).image hπ).isClosed.isOpen_compl
  d_N i u s h := fun z hz hu => A.d_N i z s (h z hz hu)

theorem Sys.fib_soft {M : Type} [TopologicalSpace M] {A : Sys M} (hA : A.Soft) {K : Set M}
    (hK : IsCompact K) {π : M → ℝ} (hπ : Continuous π) : (A.fib hK hπ).Soft := by
  intro i C₁ C₂ h₁ h₂ s₁ s₂ h
  obtain ⟨r, h3, h4⟩ := hA i (K ∩ π ⁻¹' C₁) (K ∩ π ⁻¹' C₂)
    (hK.inter_right (h₁.isClosed.preimage hπ)) (hK.inter_right (h₂.isClosed.preimage hπ))
    s₁ s₂ (by
      rintro z ⟨⟨hz, h1⟩, ⟨-, h2⟩⟩
      exact h _ ⟨h1, h2⟩ z hz rfl)
  exact ⟨r, fun u hu z hz hzu => h3 z ⟨hz, by rw [mem_preimage, hzu]; exact hu⟩,
    fun u hu z hz hzu => h4 z ⟨hz, by rw [mem_preimage, hzu]; exact hu⟩⟩

/-- The claims over the fibres of `π` give the claims over `K`. -/
theorem Sys.comp_step {M : Type} [TopologicalSpace M] {A : Sys M} (hA : A.Soft) {K : Set M}
    (hK : IsCompact K) {E : ∀ i, AddSubgroup (A.G (i+1))} (hE : A.Frame K E) {π : M → ℝ}
    (hπ : Continuous π) {a b : ℝ} (hab : a ≤ b) (hπK : ∀ z ∈ K, π z ∈ Icc a b)
    (hne : ∀ u ∈ Icc a b, ∃ z ∈ K, π z = u)
    (h : ∀ u ∈ Icc a b, A.Comp E (K ∩ {z | π z = u})) : A.Comp E K := by
  have hF : (A.fib hK hπ).Frame (Icc a b) E := by
    refine ⟨fun i e he u _ z hz _ => hE.closed i e he z hz, fun i u hu s hs => ?_,
      fun i e he u hu hb u' hu' => ?_⟩
    · obtain ⟨e, he, σ, hσ⟩ := (h u hu i).1 s (fun z hz => hs z hz.1 hz.2)
      exact ⟨e, he, σ, fun z hz hzu => hσ z ⟨hz, hzu⟩⟩
    · obtain ⟨σ, hσ⟩ := hb
      obtain ⟨z, hz, hzu⟩ := hne u hu
      obtain ⟨z', hz', hzu'⟩ := hne u' hu'
      obtain ⟨τ, hτ⟩ := (h u' hu' i).2 e he
        ⟨z', ⟨hz', hzu'⟩, hE.inj i e he z hz ⟨σ, hσ z hz hzu⟩ z' hz'⟩
      exact ⟨τ, fun y hy hyu => hτ y ⟨hy, hyu⟩⟩
  intro i
  obtain ⟨h1, h2⟩ := Sys.comp_Icc (Sys.fib_soft hA hK hπ) hab hF i
  constructor
  · intro s hs
    obtain ⟨e, he, σ, hσ⟩ := h1 s (fun u _ z hz _ => hs z hz)
    exact ⟨e, he, σ, fun z hz => hσ (π z) (hπK z hz) z hz rfl⟩
  · rintro e he ⟨z, hz, hb⟩
    obtain ⟨σ, hσ⟩ := (h (π z) (hπK z hz) i).2 e he ⟨z, ⟨hz, rfl⟩, hb⟩
    obtain ⟨τ, hτ⟩ := h2 e he ⟨π z, hπK z hz, σ, fun y hy hyu => hσ y ⟨hy, hyu⟩⟩
    exact ⟨τ, fun y hy => hτ (π y) (hπK y hy) y hy rfl⟩

/-- Constant cohomology on a compact box is computed by the frame. -/
theorem Sys.box_compact {d : ℕ} {A : Sys (Fin d → ℝ)} (hA : A.Soft) {α β : Fin d → ℝ}
    (hαβ : α ≤ β) {E : ∀ i, AddSubgroup (A.G (i+1))} (hE : A.Frame (Icc α β) E) (i : ℤ) :
    (∀ s : A.G (i+1), (∀ z ∈ Icc α β, A.d (i+1) s ∈ A.N _ z) →
      ∃ e ∈ E i, ∃ σ : A.G i, ∀ z ∈ Icc α β, s - e - A.d i σ ∈ A.N _ z) ∧
    ∀ e ∈ E i, (∃ z ∈ Icc α β, A.Bd z e) → ∃ σ : A.G i, ∀ z ∈ Icc α β, e - A.d i σ ∈ A.N _ z := by
  have key : ∀ S : Finset (Fin d), ∀ y ∈ Icc α β,
      A.Comp E (Icc α β ∩ {z | ∀ i, i ∉ S → z i = y i}) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro y hy
      have h0 : Icc α β ∩ {z | ∀ i, i ∉ (∅ : Finset (Fin d)) → z i = y i} = {y} := by
        ext z
        constructor
        · rintro ⟨-, h⟩
          exact funext fun i => h i (Finset.notMem_empty i)
        · rintro rfl
          exact ⟨hy, fun _ _ => rfl⟩
      rw [h0]
      intro i
      refine ⟨fun s hs => ?_, ?_⟩
      · obtain ⟨e, he, σ, hσ⟩ := hE.surj i y hy s (hs y rfl)
        exact ⟨e, he, σ, by rintro z rfl; exact hσ⟩
      · rintro e he ⟨z, rfl, σ, hσ⟩
        exact ⟨σ, by rintro _ rfl; exact hσ⟩
    | insert j S hj ih =>
      intro y hy
      have hcl : IsClosed {z : Fin d → ℝ | ∀ i, i ∉ insert j S → z i = y i} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const
      have hup : ∀ u ∈ Icc (α j) (β j), Function.update y j u ∈ Icc α β := by
        intro u hu
        constructor
        · intro i
          by_cases hi : i = j
          · subst hi; simpa using hu.1
          · simpa [hi] using hy.1 i
        · intro i
          by_cases hi : i = j
          · subst hi; simpa using hu.2
          · simpa [hi] using hy.2 i
      have hij : ∀ i, i ∉ insert j S → i ≠ j := by
        rintro i hi rfl
        exact hi (Finset.mem_insert_self _ _)
      refine Sys.comp_step hA (isCompact_Icc.inter_right hcl)
        (hE.mono_box inter_subset_left) (continuous_apply j) (hαβ j)
        (fun z hz => ⟨hz.1.1 j, hz.1.2 j⟩)
        (fun u hu => ⟨Function.update y j u, ⟨hup u hu, fun i hi =>
          Function.update_of_ne (hij i hi) _ _⟩, Function.update_self _ _ _⟩)
        (fun u hu => ?_)
      have h1 : Icc α β ∩ {z | ∀ i, i ∉ insert j S → z i = y i} ∩ {z | z j = u} =
          Icc α β ∩ {z | ∀ i, i ∉ S → z i = Function.update y j u i} := by
        ext z
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, fun i hi => ?_⟩
          by_cases hij : i = j
          · subst hij
            rw [Function.update_self]; exact h3
          · rw [Function.update_of_ne hij]
            exact h2 i (by simp [hij, hi])
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, fun i hi => ?_⟩, ?_⟩
          · rw [h2 i (fun h => hi (Finset.mem_insert_of_mem h)),
              Function.update_of_ne (hij i hi)]
          · have := h2 j hj
            rwa [Function.update_self] at this
      rw [h1]
      exact ih _ (hup u hu)
  have h := key Finset.univ α ⟨le_rfl, hαβ⟩ i
  have h1 : Icc α β ∩ {z | ∀ i, i ∉ (Finset.univ : Finset (Fin d)) → z i = α i} = Icc α β :=
    inter_eq_left.2 fun z _ i hi => absurd (Finset.mem_univ i) hi
  rw [h1] at h
  exact h

end Extra

section Family

/-- `A` lives on the base `S`, `D` on `S × ℝ^d`, and `Φ` is a local chain map inducing
quasi-isomorphisms from the stalk of `A` at `y` to the stalks of `D` at the points `(y, u) ∈ Ω`. -/
structure Sys.Fam {S : Type} [TopologicalSpace S] {d : ℕ} (A : Sys S) (D : Sys (S × (Fin d → ℝ)))
    (Ω : Set (S × (Fin d → ℝ))) (Φ : ∀ i, A.G i →+ D.G i) : Prop where
  comm : ∀ i s, ∀ p ∈ Ω, D.d i (Φ i s) - Φ (i+1) (A.d i s) ∈ D.N (i+1) p
  loc : ∀ i s, ∀ p ∈ Ω, s ∈ A.N i p.1 → Φ i s ∈ D.N i p
  surj : ∀ i, ∀ p ∈ Ω, ∀ t : D.G (i+1), D.d (i+1) t ∈ D.N _ p →
    ∃ s : A.G (i+1), A.d (i+1) s ∈ A.N _ p.1 ∧ D.Bd p (t - Φ (i+1) s)
  inj : ∀ i, ∀ p ∈ Ω, ∀ s : A.G (i+1), A.d (i+1) s ∈ A.N _ p.1 → D.Bd p (Φ (i+1) s) → A.Bd p.1 s

/-- A system whose `d ∘ d` vanishes only up to germs. -/
structure fam_W (M : Type) [TopologicalSpace M] where
  G : ℤ → Type
  [grp : ∀ i, AddCommGroup (G i)]
  d : ∀ i, G i →+ G (i+1)
  bdd : ∃ b : ℤ, ∀ i, i < b → ∀ s : G i, s = 0
  N : ∀ i, M → AddSubgroup (G i)
  dd : ∀ i (s : G i) z, d (i+1) (d i s) ∈ N (i+1+1) z
  open_N : ∀ i (s : G i), IsOpen {z | s ∈ N i z}
  d_N : ∀ i z (s : G i), s ∈ N i z → d i s ∈ N (i+1) z

instance fam_W.instGrp {M : Type} [TopologicalSpace M] (A : fam_W M) (i : ℤ) : AddCommGroup (A.G i) := A.grp i

/-- `Sys.exact_compact` for such systems. -/
theorem fam_exact_compact {M : Type} [TopologicalSpace M] [T3Space M] (A : fam_W M)
    (hA : ∀ i (C₁ C₂ : Set M), IsCompact C₁ → IsCompact C₂ → ∀ s₁ s₂ : A.G i,
      (∀ z ∈ C₁ ∩ C₂, s₁ - s₂ ∈ A.N i z) →
      ∃ r, (∀ z ∈ C₁, r - s₁ ∈ A.N i z) ∧ ∀ z ∈ C₂, r - s₂ ∈ A.N i z)
    (hex : ∀ z i (s : A.G (i+1)), A.d (i+1) s ∈ A.N (i+1+1) z →
      ∃ σ : A.G i, s - A.d i σ ∈ A.N (i+1) z) (i : ℤ) :
    ∀ C' : Set M, IsCompact C' → ∀ s : A.G (i+1), (∀ z ∈ C', A.d (i+1) s ∈ A.N _ z) →
      ∃ σ : A.G i, ∀ z ∈ C', s - A.d i σ ∈ A.N _ z := by
  obtain ⟨b, hb⟩ := A.bdd
  have key : ∀ n : ℕ, ∀ i : ℤ, i < b - 1 + n → ∀ C' : Set M, IsCompact C' → ∀ s : A.G (i+1),
      (∀ z ∈ C', A.d (i+1) s ∈ A.N _ z) → ∃ σ : A.G i, ∀ z ∈ C', s - A.d i σ ∈ A.N _ z := by
    intro n
    induction n with
    | zero =>
      intro i hi C' _ s _
      refine ⟨0, fun z _ => ?_⟩
      rw [hb (i+1) (by push_cast at hi; omega) (s - A.d i 0)]
      exact (A.N _ z).zero_mem
    | succ n ih =>
      intro i' hi C' hC' s hs
      obtain ⟨j, rfl⟩ : ∃ j, i' = j + 1 := ⟨i' - 1, by ring⟩
      have ihj := ih j (by push_cast at hi; omega)
      have hp : ∃ σ : A.G (j+1), ∀ z ∈ closure C' ∩ C', s - A.d (j+1) σ ∈ A.N _ z := by
        refine hC'.induction_on (p := fun S => ∃ σ : A.G (j+1), ∀ z ∈ closure S ∩ C',
          s - A.d (j+1) σ ∈ A.N _ z) ⟨0, by simp⟩ ?_ ?_ ?_
        · rintro S S' hSS ⟨σ, hσ⟩
          exact ⟨σ, fun z hz => hσ z ⟨closure_mono hSS hz.1, hz.2⟩⟩
        · rintro S₁ S₂ ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩
          have hC₁ : IsCompact (closure S₁ ∩ C') := hC'.inter_left isClosed_closure
          have hC₂ : IsCompact (closure S₂ ∩ C') := hC'.inter_left isClosed_closure
          obtain ⟨θ, hθ⟩ := ihj _ (hC₁.inter hC₂) (σ₁ - σ₂) (by
            rintro z ⟨hz1, hz2⟩
            have := (A.N _ z).sub_mem (h₂ z hz2) (h₁ z hz1)
            simpa using this)
          obtain ⟨r, hr₁, hr₂⟩ := hA _ _ _ hC₁ hC₂ σ₁ (σ₂ + A.d j θ) (by
            intro z hz
            simpa [sub_sub] using hθ z hz)
          refine ⟨r, ?_⟩
          rw [closure_union, union_inter_distrib_right]
          rintro z (hz | hz)
          · have := (A.N _ z).sub_mem (h₁ z hz) (A.d_N _ z _ (hr₁ z hz))
            simpa using this
          · have h3 := (A.N _ z).sub_mem ((A.N _ z).sub_mem (h₂ z hz)
              (A.d_N _ z _ (hr₂ z hz))) (A.dd j θ z)
            have h4 : s - A.d (j+1) r = s - A.d (j+1) σ₂ - A.d (j+1) (r - (σ₂ + A.d j θ)) -
                A.d (j+1) (A.d j θ) := by
              simp only [map_sub, map_add]; abel
            rw [h4]; exact h3
        · intro z hz
          obtain ⟨σ, hσ⟩ := hex z (j+1) s (hs z hz)
          obtain ⟨T, hT, hTc, hTN⟩ := exists_mem_nhds_isClosed_subset
            ((A.open_N _ (s - A.d (j+1) σ)).mem_nhds hσ)
          refine ⟨T, mem_nhdsWithin_of_mem_nhds hT, σ, fun z' hz' => hTN ?_⟩
          rw [hTc.closure_eq] at hz'
          exact hz'.1
      obtain ⟨σ, hσ⟩ := hp
      exact ⟨σ, fun z hz => hσ z ⟨subset_closure hz, hz⟩⟩
  exact key (i - (b - 1)).toNat.succ i (by push_cast; omega)

/-- The cone of `Φ` near the compact set `K`, as a system on the base. -/
def fam_cone {S : Type} [TopologicalSpace S] [T3Space S] {d : ℕ} {A : Sys S}
    {D : Sys (S × (Fin d → ℝ))} {Ω : Set (S × (Fin d → ℝ))} {Φ : ∀ i, A.G i →+ D.G i}
    (h : Sys.Fam A D Ω Φ) {K : Set (S × (Fin d → ℝ))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    fam_W S where
  G i := A.G (i+1) × D.G i
  d i := AddMonoidHom.mk' (fun x => (A.d (i+1) x.1, Φ (i+1) x.1 - D.d i x.2)) (by
    intro x y
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_add, Prod.fst_add, map_add]; abel)
  bdd := by
    obtain ⟨b, hb⟩ := A.bdd
    obtain ⟨c, hc⟩ := D.bdd
    exact ⟨min (b-1) c, fun i hi x => Prod.ext (hb _ (by omega) _) (hc _ (by omega) _)⟩
  N i y :=
    { carrier := {x | ∀ u, (y, u) ∈ K → x.1 ∈ A.N (i+1) y ∧ x.2 ∈ D.N i (y, u)}
      add_mem' := fun h h' u hu => ⟨(A.N _ y).add_mem (h u hu).1 (h' u hu).1,
        (D.N _ _).add_mem (h u hu).2 (h' u hu).2⟩
      zero_mem' := fun u _ => ⟨(A.N _ y).zero_mem, (D.N _ _).zero_mem⟩
      neg_mem' := fun h u hu => ⟨(A.N _ y).neg_mem (h u hu).1, (D.N _ _).neg_mem (h u hu).2⟩ }
  dd i x y u hu := by
    refine ⟨?_, ?_⟩
    · change A.d (i+1+1) (A.d (i+1) x.1) ∈ A.N _ y
      rw [A.dd]; exact (A.N _ y).zero_mem
    · change Φ (i+1+1) (A.d (i+1) x.1) - D.d (i+1) (Φ (i+1) x.1 - D.d i x.2) ∈ D.N _ (y, u)
      have h1 := (D.N _ _).neg_mem (h.comm (i+1) x.1 (y, u) (hKΩ hu))
      have h2 : Φ (i+1+1) (A.d (i+1) x.1) - D.d (i+1) (Φ (i+1) x.1 - D.d i x.2) =
          -(D.d (i+1) (Φ (i+1) x.1) - Φ (i+1+1) (A.d (i+1) x.1)) := by
        rw [map_sub, D.dd]; abel
      rw [h2]; exact h1
  open_N i x := by
    have h1 : {y | ∀ u, (y, u) ∈ K → x.1 ∈ A.N (i+1) y ∧ x.2 ∈ D.N i (y, u)} =
        (Prod.fst '' (K \ {p | x.1 ∈ A.N (i+1) p.1 ∧ x.2 ∈ D.N i p}))ᶜ := by
      ext y
      constructor
      · rintro h ⟨p, hp, rfl⟩
        exact hp.2 (h p.2 hp.1)
      · intro h u hu
        by_contra h'
        exact h ⟨(y, u), ⟨hu, h'⟩, rfl⟩
    change IsOpen {y | ∀ u, (y, u) ∈ K → x.1 ∈ A.N (i+1) y ∧ x.2 ∈ D.N i (y, u)}
    rw [h1]
    exact ((hK.diff (((A.open_N _ x.1).preimage continuous_fst).inter
      (D.open_N _ x.2))).image continuous_fst).isClosed.isOpen_compl
  d_N i y x hx u hu := ⟨A.d_N _ _ _ (hx u hu).1,
    (D.N _ _).sub_mem (h.loc _ _ _ (hKΩ hu) (hx u hu).1) (D.d_N _ _ _ (hx u hu).2)⟩

/-- The stalk of the cone at `y` is exact: constant cohomology along the box fibre. -/
theorem fam_exAt {S : Type} [TopologicalSpace S] [T3Space S] {d : ℕ} {A : Sys S}
    {D : Sys (S × (Fin d → ℝ))} {Ω : Set (S × (Fin d → ℝ))} {Φ : ∀ i, A.G i →+ D.G i}
    (h : Sys.Fam A D Ω Φ) (hD : D.Flab) {K : Set (S × (Fin d → ℝ))} (hKΩ : K ⊆ Ω)
    (y : S) (hbox : ∃ α β : Fin d → ℝ, {u | (y, u) ∈ K} = Icc α β)
    (i : ℤ) (s : A.G (i+1+1)) (t : D.G (i+1))
    (hst : ∀ u, (y, u) ∈ K → A.d (i+1+1) s ∈ A.N _ y ∧
      Φ (i+1+1) s - D.d (i+1) t ∈ D.N _ (y, u)) :
    ∃ (s' : A.G (i+1)) (t' : D.G i), ∀ u, (y, u) ∈ K → s - A.d (i+1) s' ∈ A.N _ y ∧
      t - Φ (i+1) s' - D.d i t' ∈ D.N _ (y, u) := by
  by_cases hne : ∃ u, (y, u) ∈ K
  swap
  · exact ⟨0, 0, fun u hu => (hne ⟨u, hu⟩).elim⟩
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨α, β, hαβ⟩ := hbox
  have hmem : ∀ u, u ∈ Icc α β ↔ (y, u) ∈ K := fun u => by rw [← hαβ]; rfl
  have hc : Continuous fun u : Fin d → ℝ => (y, u) := by fun_prop
  have hle : α ≤ β := ((hmem u₀).2 hu₀).1.trans ((hmem u₀).2 hu₀).2
  have hF : (D.pull (fun u : Fin d → ℝ => (y, u)) hc).Frame (Icc α β)
      (fun i => ((A.N (i+1+1) y).comap (A.d (i+1))).map (Φ (i+1))) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro i _ ⟨a, ha, rfl⟩ u hu
      have hp := hKΩ ((hmem u).1 hu)
      have h1 := (D.N _ (y, u)).add_mem (h.comm (i+1) a _ hp) (h.loc _ _ _ hp ha)
      rw [sub_add_cancel] at h1
      exact h1
    · intro i u hu t ht
      obtain ⟨a, ha, hb⟩ := h.surj i (y, u) (hKΩ ((hmem u).1 hu)) t ht
      exact ⟨_, ⟨a, ha, rfl⟩, hb⟩
    · rintro i _ ⟨a, ha, rfl⟩ u hu hb u' hu'
      obtain ⟨σ, hσ⟩ := h.inj i (y, u) (hKΩ ((hmem u).1 hu)) a ha hb
      have hp := hKΩ ((hmem u').1 hu')
      refine ⟨Φ i σ, ?_⟩
      have h1 := (D.N _ (y, u')).sub_mem (h.loc _ _ _ hp hσ) (h.comm i σ _ hp)
      have h2 : Φ (i+1) a - D.d i (Φ i σ) =
          Φ (i+1) (a - A.d i σ) - (D.d i (Φ i σ) - Φ (i+1) (A.d i σ)) := by
        rw [map_sub]; abel
      change Φ (i+1) a - D.d i (Φ i σ) ∈ D.N _ (y, u')
      rw [h2]; exact h1
  obtain ⟨s₁, hs₁⟩ := h.inj (i+1) (y, u₀) (hKΩ hu₀) s (hst u₀ hu₀).1 ⟨t, (hst u₀ hu₀).2⟩
  obtain ⟨_, ⟨s₂, hs₂, rfl⟩, t₂, ht₂⟩ := (Sys.box_compact (Sys.pull_soft hD.soft _ hc
    (fun u u' huu => (Prod.ext_iff.1 huu).2)) hle hF i).1 (t - Φ (i+1) s₁) (by
      intro u hu
      have hK := (hmem u).1 hu
      have hp := hKΩ hK
      have h1 := (D.N _ (y, u)).sub_mem ((D.N _ (y, u)).sub_mem (h.loc _ _ _ hp hs₁)
        (hst u hK).2) (h.comm (i+1) s₁ _ hp)
      have h2 : D.d (i+1) (t - Φ (i+1) s₁) = Φ (i+1+1) (s - A.d (i+1) s₁) -
          (Φ (i+1+1) s - D.d (i+1) t) -
          (D.d (i+1) (Φ (i+1) s₁) - Φ (i+1+1) (A.d (i+1) s₁)) := by
        rw [map_sub, map_sub]; abel
      change D.d (i+1) (t - Φ (i+1) s₁) ∈ D.N _ (y, u)
      rw [h2]; exact h1)
  refine ⟨s₁ + s₂, t₂, fun u hu => ⟨?_, ?_⟩⟩
  · have h2 : s - A.d (i+1) (s₁ + s₂) = s - A.d (i+1) s₁ - A.d (i+1) s₂ := by
      rw [map_add]; abel
    rw [h2]; exact (A.N _ y).sub_mem hs₁ hs₂
  · have h2 : t - Φ (i+1) (s₁ + s₂) - D.d i t₂ =
        t - Φ (i+1) s₁ - Φ (i+1) s₂ - D.d i t₂ := by
      rw [map_add]; abel
    rw [h2]; exact ht₂ u ((hmem u).2 hu)

/-- Exactness of the cone near a compact set with box fibres. -/
theorem fam_near {S : Type} [TopologicalSpace S] [T3Space S] {d : ℕ} {A : Sys S}
    {D : Sys (S × (Fin d → ℝ))} {Ω : Set (S × (Fin d → ℝ))} {Φ : ∀ i, A.G i →+ D.G i}
    (h : Sys.Fam A D Ω Φ) (hA : A.Flab) (hD : D.Flab) {K : Set (S × (Fin d → ℝ))}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hbox : ∀ y, ∃ α β : Fin d → ℝ, {u | (y, u) ∈ K} = Icc α β)
    (i : ℤ) (s : A.G (i+1+1)) (t : D.G (i+1))
    (hs : ∀ p ∈ K, A.d (i+1+1) s ∈ A.N _ p.1)
    (ht : ∀ p ∈ K, Φ (i+1+1) s - D.d (i+1) t ∈ D.N _ p) :
    ∃ (s' : A.G (i+1)) (t' : D.G i), ∀ p ∈ K, s - A.d (i+1) s' ∈ A.N _ p.1 ∧
      t - Φ (i+1) s' - D.d i t' ∈ D.N _ p := by
  have hneg : ∀ (i : ℤ) (t : D.G (i+1)) (a : A.G (i+1)) (b : D.G i),
      t - Φ (i+1) a - D.d i (-b) = t - (Φ (i+1) a - D.d i b) := by
    intro i t a b; rw [map_neg]; abel
  obtain ⟨σ, hσ⟩ := fam_exact_compact (fam_cone h hK hKΩ) (by
      intro i C₁ C₂ h₁ h₂ x₁ x₂ hx
      have hKc := hK.image continuous_fst
      obtain ⟨r, h3, h4⟩ := hA.soft (i+1) (C₁ ∩ Prod.fst '' K) (C₂ ∩ Prod.fst '' K)
        (h₁.inter hKc) (h₂.inter hKc) x₁.1 x₂.1 (by
          rintro _ ⟨⟨h5, p, hp, rfl⟩, h6, -⟩
          exact (hx p.1 ⟨h5, h6⟩ p.2 hp).1)
      obtain ⟨r', h5, h6⟩ := hD.soft i (K ∩ Prod.fst ⁻¹' C₁) (K ∩ Prod.fst ⁻¹' C₂)
        (hK.inter_right (h₁.isClosed.preimage continuous_fst))
        (hK.inter_right (h₂.isClosed.preimage continuous_fst)) x₁.2 x₂.2 (by
          rintro p ⟨⟨hp, h7⟩, -, h8⟩
          exact (hx p.1 ⟨h7, h8⟩ p.2 hp).2)
      exact ⟨(r, r'), fun y hy u hu => ⟨h3 y ⟨hy, _, hu, rfl⟩, h5 _ ⟨hu, hy⟩⟩,
        fun y hy u hu => ⟨h4 y ⟨hy, _, hu, rfl⟩, h6 _ ⟨hu, hy⟩⟩⟩) (by
      intro y i x hx
      obtain ⟨s', t', hst⟩ := fam_exAt h hD hKΩ y (hbox y) i x.1 x.2 hx
      refine ⟨(s', -t'), fun u hu => ⟨(hst u hu).1, ?_⟩⟩
      change x.2 - (Φ (i+1) s' - D.d i (-t')) ∈ D.N _ (y, u)
      rw [← hneg, neg_neg]
      exact (hst u hu).2) i (Prod.fst '' K) (hK.image continuous_fst) (s, t) (by
      rintro _ ⟨p, hp, rfl⟩ u hu
      exact ⟨hs (p.1, u) hu, ht (p.1, u) hu⟩)
  refine ⟨σ.1, -σ.2, fun p hp => ⟨(hσ p.1 ⟨p, hp, rfl⟩ p.2 hp).1, ?_⟩⟩
  rw [hneg]
  exact (hσ p.1 ⟨p, hp, rfl⟩ p.2 hp).2

/-- Homotopy invariance with parameters: over a region exhausted by compact sets with box fibres,
the cone of `Φ` is exact. -/
theorem Sys.Fam.exact {S : Type} [TopologicalSpace S] [T3Space S] {d : ℕ} {A : Sys S}
    {D : Sys (S × (Fin d → ℝ))} {Ω : Set (S × (Fin d → ℝ))} {Φ : ∀ i, A.G i →+ D.G i}
    (h : Sys.Fam A D Ω Φ) (hA : A.Flab) (hD : D.Flab) {Z : ℕ → Set (S × (Fin d → ℝ))}
    (hZ : ∀ m, IsCompact (Z m)) (hZi : ∀ m, Z m ⊆ interior (Z (m+1))) (hΩ : ⋃ m, Z m = Ω)
    (hbox : ∀ m y, ∃ α β : Fin d → ℝ, {u | (y, u) ∈ Z m} = Icc α β)
    (i : ℤ) (s : A.G (i+1+1)) (t : D.G (i+1))
    (hs : ∀ p ∈ Ω, A.d (i+1+1) s ∈ A.N _ p.1)
    (ht : ∀ p ∈ Ω, Φ (i+1+1) s - D.d (i+1) t ∈ D.N _ p) :
    ∃ (s' : A.G (i+1)) (t' : D.G i), (∀ p ∈ Ω, s - A.d (i+1) s' ∈ A.N _ p.1) ∧
      ∀ p ∈ Ω, t - Φ (i+1) s' - D.d i t' ∈ D.N _ p := by
  have hsub : ∀ m, Z m ⊆ Ω := fun m => hΩ ▸ subset_iUnion Z m
  have hmono : ∀ n, Z n ⊆ Z (n+1) := fun n => (hZi n).trans interior_subset
  have near := fun m => fam_near h hA hD (hZ m) (hsub m) (hbox m)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
  let P : ℕ → Type := fun n => {x : A.G (j+1+1) × D.G (j+1) // ∀ p ∈ Z n,
    s - A.d (j+1+1) x.1 ∈ A.N _ p.1 ∧ t - Φ (j+1+1) x.1 - D.d (j+1) x.2 ∈ D.N _ p}
  have near' : ∀ n, Nonempty (P n) := fun n => by
    obtain ⟨a, b, hab⟩ := near n (j+1) s t (fun p hp => hs p (hsub n hp))
      (fun p hp => ht p (hsub n hp))
    exact ⟨⟨(a, b), hab⟩⟩
  have step : ∀ n (x : P n), ∃ x' : P (n+1), ∀ p ∈ Z n,
      x'.1.1 - x.1.1 ∈ A.N _ p.1 ∧ x'.1.2 - x.1.2 ∈ D.N _ p := by
    rintro n ⟨⟨x₁, x₂⟩, hx⟩
    obtain ⟨⟨⟨σ, τ⟩, hσ⟩⟩ := near' (n+1)
    simp only at hx hσ
    obtain ⟨a, b, hab⟩ := near n j (σ - x₁) (x₂ - τ) (fun p hp => by
      have h1 := (A.N _ p.1).sub_mem (hx p hp).1 (hσ p (hmono n hp)).1
      have h2 : A.d (j+1+1) (σ - x₁) =
          s - A.d (j+1+1) x₁ - (s - A.d (j+1+1) σ) := by rw [map_sub]; abel
      rw [h2]; exact h1) (fun p hp => by
      have h1 := (D.N _ p).sub_mem (hx p hp).2 (hσ p (hmono n hp)).2
      have h2 : Φ (j+1+1) (σ - x₁) - D.d (j+1) (x₂ - τ) =
          t - Φ (j+1+1) x₁ - D.d (j+1) x₂ - (t - Φ (j+1+1) σ - D.d (j+1) τ) := by
        rw [map_sub, map_sub]; abel
      rw [h2]; exact h1)
    refine ⟨⟨(σ - A.d (j+1) a, τ + Φ (j+1) a + D.d j b), fun p hp => ⟨?_, ?_⟩⟩,
      fun p hp => ⟨?_, ?_⟩⟩
    · change s - A.d (j+1+1) (σ - A.d (j+1) a) ∈ A.N _ p.1
      rw [map_sub, A.dd, sub_zero]
      exact (hσ p hp).1
    · change t - Φ (j+1+1) (σ - A.d (j+1) a) -
        D.d (j+1) (τ + Φ (j+1) a + D.d j b) ∈ D.N _ p
      have h1 := (D.N _ p).sub_mem (hσ p hp).2 (h.comm (j+1) a p (hsub _ hp))
      have h2 : t - Φ (j+1+1) (σ - A.d (j+1) a) - D.d (j+1) (τ + Φ (j+1) a + D.d j b) =
          t - Φ (j+1+1) σ - D.d (j+1) τ -
            (D.d (j+1) (Φ (j+1) a) - Φ (j+1+1) (A.d (j+1) a)) := by
        rw [map_sub, map_add, map_add, D.dd]; abel
      rw [h2]; exact h1
    · change σ - A.d (j+1) a - x₁ ∈ A.N _ p.1
      have h2 : σ - A.d (j+1) a - x₁ = σ - x₁ - A.d (j+1) a := by abel
      rw [h2]; exact (hab p hp).1
    · change τ + Φ (j+1) a + D.d j b - x₂ ∈ D.N _ p
      have h2 : τ + Φ (j+1) a + D.d j b - x₂ = -(x₂ - τ - Φ (j+1) a - D.d j b) := by abel
      rw [h2]; exact (D.N _ p).neg_mem (hab p hp).2
  choose f hf using step
  let g : ∀ n, P n := fun n => Nat.rec (near' 0).some (fun n x => f n x) n
  have hg : ∀ n, ∀ p ∈ Z n, (g (n+1)).1.1 - (g n).1.1 ∈ A.N _ p.1 ∧
      (g (n+1)).1.2 - (g n).1.2 ∈ D.N _ p := fun n => hf n (g n)
  have hg' : ∀ n k, ∀ p ∈ Z n, (g (n+k)).1.1 - (g n).1.1 ∈ A.N _ p.1 ∧
      (g (n+k)).1.2 - (g n).1.2 ∈ D.N _ p := by
    intro n k
    induction k with
    | zero => intro p _; simp [(A.N _ p.1).zero_mem, (D.N _ p).zero_mem]
    | succ k ih =>
      intro p hp
      have h1 := hg (n+k) p (monotone_nat_of_le_succ hmono (by omega : n ≤ n+k) hp)
      have h2 := (A.N _ p.1).add_mem h1.1 (ih p hp).1
      have h3 := (D.N _ p).add_mem h1.2 (ih p hp).2
      rw [sub_add_sub_cancel] at h2 h3
      exact ⟨h2, h3⟩
  obtain ⟨r, hr⟩ := hA _ ℕ (fun n => Prod.fst '' interior (Z n)) (fun n => (g n).1.1)
    (fun n => isOpenMap_fst _ isOpen_interior) (by
      rintro a b z ⟨⟨p, hp, hpz⟩, q, hq, hqz⟩
      rcases le_total a b with hab | hab
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        have := (A.N _ p.1).neg_mem (hg' a k p (interior_subset hp)).1
        rw [neg_sub, hpz] at this
        exact this
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        have := (hg' b k q (interior_subset hq)).1
        rw [hqz] at this
        exact this)
  obtain ⟨r', hr'⟩ := hD _ ℕ (fun n => interior (Z n)) (fun n => (g n).1.2)
    (fun n => isOpen_interior) (by
      rintro a b p ⟨hp, hq⟩
      rcases le_total a b with hab | hab
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        have := (D.N _ p).neg_mem (hg' a k p (interior_subset hp)).2
        rw [neg_sub] at this
        exact this
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        exact (hg' b k p (interior_subset hq)).2)
  have fin : ∀ p ∈ Ω, s - A.d (j+1+1) r ∈ A.N _ p.1 ∧
      t - Φ (j+1+1) r - D.d (j+1) r' ∈ D.N _ p := by
    intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hΩ.symm ▸ hp)
    have h1 := (g (n+1)).2 p (hmono n hn)
    have h2 := hr (n+1) p.1 ⟨p, hZi n hn, rfl⟩
    have h3 := hr' (n+1) p (hZi n hn)
    constructor
    · have h4 := (A.N _ p.1).sub_mem h1.1 (A.d_N _ _ _ h2)
      have h5 : s - A.d (j+1+1) r = s - A.d (j+1+1) (g (n+1)).1.1 -
          A.d (j+1+1) (r - (g (n+1)).1.1) := by rw [map_sub]; abel
      rw [h5]; exact h4
    · have h4 := (D.N _ p).sub_mem ((D.N _ p).sub_mem h1.2 (h.loc _ _ p hp h2))
        (D.d_N _ _ _ h3)
      have h5 : t - Φ (j+1+1) r - D.d (j+1) r' =
          t - Φ (j+1+1) (g (n+1)).1.1 - D.d (j+1) (g (n+1)).1.2 -
            Φ (j+1+1) (r - (g (n+1)).1.1) - D.d (j+1) (r' - (g (n+1)).1.2) := by
        rw [map_sub, map_sub]; abel
      rw [h5]; exact h4
  exact ⟨r, r', fun p hp => (fin p hp).1, fun p hp => (fin p hp).2⟩

end Family

section Cone
variable {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
  {r : ℂ → X → X} {I K : SheafComplex k X} {J : SheafComplex k (X × ℂ)}

/-- The part of the exponential cover of `f` above `Y`. -/
def Cov (f : X → ℂ) (Y : Set X) : Set (X × ℂ) := {c | c ∈ Cover f ∧ c.1 ∈ Y}

/-- Sections of the inverse image of `I` on a subset `A` of `X × ℂ`. -/
def secOn (I : SheafComplex k X) (A : Set (X × ℂ)) (i : ℤ) : AddSubgroup (∀ c : X × ℂ, I.V i c.1) where
  carrier := {s | On I Prod.fst A i s}
  zero_mem' := fun y _ => ⟨0, (I.localSections i y.1).zero_mem, Eventually.of_forall fun _ => rfl⟩
  add_mem' := by
    intro s t hs ht y hy
    obtain ⟨s', hs', h1⟩ := hs y hy
    obtain ⟨t', ht', h2⟩ := ht y hy
    refine ⟨s' + t', (I.localSections i y.1).add_mem hs' ht', ?_⟩
    filter_upwards [h1, h2] with z h3 h4
    simp [h3, h4]
  neg_mem' := by
    intro s hs y hy
    obtain ⟨s', hs', h1⟩ := hs y hy
    refine ⟨-s', (I.localSections i y.1).neg_mem hs', ?_⟩
    filter_upwards [h1] with z h3
    simp [h3]

/-- The standing hypotheses on the base maps: `q` for sections of `I`, `q'` for sections of `K`. -/
structure Base (r : ℂ → X → X) (f : X → ℂ) (Y : Set X) (q q' : X → B) : Prop where
  cont_r : Continuous fun p : ℂ × X => r p.1 p.2
  cont_f : Continuous f
  hom : ∀ t v, f (r t v) = t * f v
  open_Y : IsOpen Y
  inv_Y : ∀ t ≠ 0, ∀ v ∈ Y, r t v ∈ Y
  cont_q : ∀ v ∈ Y, f v ≠ 0 → ContinuousAt q v
  cont_q' : ∀ v ∈ Y, f v ≠ 0 → ContinuousAt q' v
  lim : ∀ v ∈ Y, f v ≠ 0 → Tendsto (fun p : X × ℂ => q (a r p)) (comap b (𝓝 (v, 0))) (𝓝 (q' v))

/-- Elements of degree `i` of the cone of `I`-sections → `K`-sections over `Cov f Y`. -/
abbrev ConeG (I K : SheafComplex k X) (f : X → ℂ) (Y : Set X) (i : ℤ) : Type :=
  ↥(secOn I (Cov f Y) (i+1)) × ↥(secOn K (Cov f Y) i)

theorem cn_continuous_b : Continuous (b : X × ℂ → X × ℂ) :=
  continuous_fst.prodMk (Complex.continuous_exp.comp continuous_snd)

/-- Neighbourhoods of a fibre contain open ones. -/
theorem cn_eventually_comap_nhds {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {g : Y → Z}
    (hg : Continuous g) {z : Z} {P : Y → Prop} (h : ∀ᶠ y in comap g (𝓝 z), P y) :
    ∀ᶠ y in comap g (𝓝 z), ∀ᶠ y' in 𝓝 y, P y' := by
  rw [eventually_comap] at h ⊢
  filter_upwards [eventually_eventually_nhds.2 h] with z' hz' y hy
  subst hy
  exact (hg.continuousAt.eventually hz').mono fun y' hy' => hy' y' rfl

/-- `sp` only depends on germs along the fibre, for arbitrary families. -/
theorem cn_sp_zero (M : Specialization r I J K) {i : ℤ} {x : X} {s : ∀ p, J.V i p}
    (h : ∀ᶠ p in comap b (𝓝 (x, (0:ℂ))), s p = 0) : M.sp i x s = 0 := by
  have hv : (Push J b (x, 0)).valid i s :=
    (cn_eventually_comap_nhds cn_continuous_b h).mono fun p hp =>
      J.localAt i p 0 s (hp.mono fun y hy => hy.symm) (J.localSections i p).zero_mem
  exact eventually_top.1 (((M.quasi x).1 i s hv).2.1 h) ()

theorem cn_sp_congr (M : Specialization r I J K) {i : ℤ} {x : X} {s t : ∀ p, J.V i p}
    (h : ∀ᶠ p in comap b (𝓝 (x, (0:ℂ))), s p = t p) : M.sp i x s = M.sp i x t := by
  rw [← sub_eq_zero, ← map_sub]
  exact cn_sp_zero M (h.mono fun p hp => sub_eq_zero.2 hp)

theorem cn_sp_d (M : Specialization r I J K) {i : ℤ} {x : X} {s : ∀ p, J.V i p}
    (hs : (Push J b (x, 0)).valid i s) :
    K.d i x (M.sp i x s) = M.sp (i+1) x (fun p => J.d i p (s p)) :=
  eventually_top.1 ((M.quasi x).1 i s hs).2.2 ()

theorem cn_pull_d (M : Specialization r I J K) (i : ℤ) (p : X × ℂ) (u : I.V i (a r p)) :
    J.d i p (M.pull.map i p u) = M.pull.map (i+1) p (I.d i (a r p) u) :=
  eventually_top.1 ((M.pull.quasi p).1 i (fun _ => u) trivial).2.2 ()

/-- Pulling a section back along `p ↦ (a r p, z p)` gives a germ of a section of `J`. -/
theorem cn_valid_pull (M : Specialization r I J K) (har : Continuous (a r)) {i : ℤ}
    {A : Set (X × ℂ)} {s : ∀ q : X × ℂ, I.V i q.1} (hs : On I Prod.fst A i s) {x : X}
    {z : X × ℂ → ℂ}
    (h : ∀ᶠ p in comap b (𝓝 (x, (0:ℂ))), (a r p, z p) ∈ A ∧ ContinuousAt z p) :
    (Push J b (x, 0)).valid i (fun p => M.pull.map i p (s (a r p, z p))) := by
  refine (cn_eventually_comap_nhds cn_continuous_b h).mono fun p hp => ?_
  have hp0 := hp.self_of_nhds
  obtain ⟨t, ht, hst⟩ := hs (a r p, z p) hp0.1
  have htend : Tendsto (fun p' => (a r p', z p')) (𝓝 p) (𝓝[A] (a r p, z p)) :=
    tendsto_nhdsWithin_iff.2 ⟨har.continuousAt.prodMk hp0.2, hp.mono fun y hy => hy.1⟩
  refine J.localAt i p _ _ ?_ (M.pull.sections i p t ht)
  exact (htend.eventually hst).mono fun p' hp' => congrArg (M.pull.map i p') hp'.symm

theorem cn_continuous_a (hr : Continuous fun q : ℂ × X => r q.1 q.2) : Continuous (a r) :=
  hr.comp ((Complex.continuous_exp.comp continuous_snd).prodMk continuous_fst)

theorem cn_exp_inj_small {u v : ℂ} (h : Complex.exp u = Complex.exp v) (huv : ‖u - v‖ < 3) :
    u = v := by
  have h1 : Complex.exp (u - v) = Complex.exp 0 := by
    rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero _), Complex.exp_zero]
  have h2 : |(u - v).im| < 3 := (Complex.abs_im_le_norm _).trans_lt huv
  have h3 := Real.pi_gt_three
  rw [abs_lt] at h2
  have := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith)
    (by simpa using Real.pi_pos) (by simpa using Real.pi_pos.le) h1
  exact sub_eq_zero.1 this

theorem cn_eventually_fst {v : X} {P : X → Prop} (h : ∀ᶠ v' in 𝓝 v, P v') :
    ∀ᶠ p : X × ℂ in comap b (𝓝 (v, (0:ℂ))), P p.1 := by
  have h1 : Tendsto Prod.fst (𝓝 (v, (0:ℂ))) (𝓝 v) := continuous_fst.tendsto (v, (0:ℂ))
  have h2 := (h1.eventually h).comap b
  exact h2

omit [TopologicalSpace X] in
theorem cn_cover_ne {f : X → ℂ} {q : X × ℂ} (hq : q ∈ Cover f) : f q.1 ≠ 0 := by
  rw [show f q.1 = Complex.exp q.2 from hq]; exact Complex.exp_ne_zero _

theorem cn_log_small {f : X → ℂ} (hf : Continuous f) {v : X} (hv : f v ≠ 0) :
    ∀ᶠ v' in 𝓝 v, f v' ≠ 0 ∧ f v' / f v ∈ Complex.slitPlane ∧
      ‖Complex.log (f v' / f v)‖ < 1 := by
  have h1 : Tendsto (fun v' => f v' / f v) (𝓝 v) (𝓝 1) := by
    have := (hf.div_const (f v)).tendsto v
    rwa [div_self hv] at this
  have h2 : Tendsto (fun v' => ‖Complex.log (f v' / f v)‖) (𝓝 v) (𝓝 0) := by
    have := ((continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp h1).norm
    simpa using this
  exact (hf.continuousAt.eventually_ne hv).and
    ((h1.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)).and
      (h2.eventually (gt_mem_nhds one_pos)))

omit [TopologicalSpace X] in
theorem cn_exp_liftLog {f : X → ℂ} {q p : X × ℂ} (hq : q ∈ Cover f) (hp : f p.1 ≠ 0) :
    Complex.exp (LiftLog f q p) = Complex.exp p.2 * f p.1 := by
  have hq0 := cn_cover_ne hq
  rw [LiftLog, Complex.exp_add, Complex.exp_add, Complex.exp_log (div_ne_zero hp hq0),
    ← show f q.1 = Complex.exp q.2 from hq]
  field_simp

theorem cn_liftLog_mem {f : X → ℂ} (hf : Continuous f) (hfr : ∀ t v, f (r t v) = t * f v)
    {q : X × ℂ} (hq : q ∈ Cover f) :
    ∀ᶠ p in comap b (𝓝 (q.1, (0:ℂ))),
      (a r p, LiftLog f q p) ∈ Cover f ∧ ContinuousAt (LiftLog f q) p := by
  refine (cn_eventually_fst (cn_log_small hf (cn_cover_ne hq))).mono fun p hp => ⟨?_, ?_⟩
  · exact (hfr _ _).trans (cn_exp_liftLog hq hp.1).symm
  · exact (continuousAt_const.add (((hf.comp continuous_fst).continuousAt.div_const _).clog
      hp.2.1)).add continuousAt_snd

theorem cn_liftLog_eq {f : X → ℂ} (hf : Continuous f) {q : X × ℂ} (hq : q ∈ Cover f) :
    ∀ᶠ q' in 𝓝[Cover f] q, ∀ᶠ p in comap b (𝓝 (q'.1, (0:ℂ))),
      LiftLog f q' p = LiftLog f q p := by
  have e2 : ∀ᶠ q' in 𝓝 q, ∀ᶠ v in 𝓝 q'.1, f v ≠ 0 ∧ f v / f q.1 ∈ Complex.slitPlane ∧
      ‖Complex.log (f v / f q.1)‖ < 1 :=
    (continuous_fst.tendsto q).eventually
      (eventually_eventually_nhds.2 (cn_log_small hf (cn_cover_ne hq)))
  have e3 : ∀ᶠ q' in 𝓝 q, ‖q'.2 - q.2‖ < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds e2, mem_nhdsWithin_of_mem_nhds e3,
    self_mem_nhdsWithin] with q' h1 h2 h3
  refine (cn_eventually_fst (h1.and (cn_log_small hf (cn_cover_ne h3)))).mono fun p hp => ?_
  obtain ⟨⟨hp0, -, hp1⟩, -, -, hp2⟩ := hp
  refine cn_exp_inj_small ((cn_exp_liftLog h3 hp0).trans (cn_exp_liftLog hq hp0).symm) ?_
  calc ‖LiftLog f q' p - LiftLog f q p‖
      = ‖(q'.2 - q.2) + (Complex.log (f p.1 / f q'.1) - Complex.log (f p.1 / f q.1))‖ := by
        unfold LiftLog; congr 1; ring
    _ ≤ ‖q'.2 - q.2‖ + (‖Complex.log (f p.1 / f q'.1)‖ + ‖Complex.log (f p.1 / f q.1)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ < 3 := by linarith

/-- The orbit of a point near `c.1`, lifted by `LiftLog`, stays in the cover above `Y`. -/
theorem cn_mem {f : X → ℂ} {Y : Set X} {q q' : X → B} (hB : Base r f Y q q') {c : X × ℂ}
    (hc : c ∈ Cov f Y) : ∀ᶠ p in comap b (𝓝 (c.1, (0:ℂ))),
      (a r p, LiftLog f c p) ∈ Cov f Y ∧ ContinuousAt (LiftLog f c) p := by
  filter_upwards [cn_liftLog_mem hB.cont_f hB.hom hc.1,
    cn_eventually_fst (hB.open_Y.mem_nhds hc.2)] with p h1 h2
  exact ⟨⟨h1.1, hB.inv_Y _ (Complex.exp_ne_zero _) _ h2⟩, h1.2⟩

/-- Pointwise compatibility of the comparison map with sections and differentials. -/
theorem transfer_on (M : Specialization r I J K) {f : X → ℂ} {Y : Set X} {q q' : X → B}
    (hB : Base r f Y q q') (i : ℤ) (s : ∀ c : X × ℂ, I.V i c.1) (hs : On I Prod.fst (Cov f Y) i s) :
    On K Prod.fst (Cov f Y) i (Transfer M (LiftLog f) i s) ∧
    ∀ c ∈ Cov f Y, K.d i c.1 (Transfer M (LiftLog f) i s c) =
      Transfer M (LiftLog f) (i+1) (fun c => I.d i c.1 (s c)) c := by
  have key : ∀ c ∈ Cov f Y,
      (Push J b (c.1, 0)).valid i (fun p => M.pull.map i p (s (a r p, LiftLog f c p))) :=
    fun c hc => cn_valid_pull M (cn_continuous_a hB.cont_r) hs (cn_mem hB hc)
  refine ⟨fun c hc => ⟨fun v' => M.sp i v' (fun p => M.pull.map i p (s (a r p, LiftLog f c p))),
    M.sections i c.1 _ (key c hc), ?_⟩, fun c hc => ?_⟩
  · have h3 : ∀ᶠ c' in 𝓝[Cov f Y] c, ∀ᶠ p in comap b (𝓝 (c'.1, (0:ℂ))),
        LiftLog f c' p = LiftLog f c p :=
      (cn_liftLog_eq hB.cont_f hc.1).filter_mono (nhdsWithin_mono _ fun _ h => h.1)
    have hcg : ∀ p, ∀ u v : ℂ, u = v →
        M.pull.map i p (s (a r p, u)) = M.pull.map i p (s (a r p, v)) := by
      rintro p u _ rfl; rfl
    exact h3.mono fun c' hc' => cn_sp_congr M (hc'.mono fun p hp => hcg p _ _ hp)
  · exact (cn_sp_d M (key c hc)).trans
      (congrArg (M.sp (i+1) c.1) (funext fun p => cn_pull_d M i p _))

/-- Locality of the comparison map over the base. -/
theorem transfer_local (M : Specialization r I J K) {f : X → ℂ} {Y : Set X} {q q' : X → B}
    (hB : Base r f Y q q') (i : ℤ) (s : ∀ c : X × ℂ, I.V i c.1) (hs : On I Prod.fst (Cov f Y) i s)
    (U : Set B) (hU : IsOpen U) (h0 : ∀ c ∈ Cov f Y, q c.1 ∈ U → s c = 0) :
    ∀ c ∈ Cov f Y, q' c.1 ∈ U → Transfer M (LiftLog f) i s c = 0 := by
  intro c hc hcU
  refine cn_sp_zero M ?_
  filter_upwards [cn_mem hB hc,
    (hB.lim c.1 hc.2 (cn_cover_ne hc.1)).eventually (hU.mem_nhds hcU)] with p h1 h2
  exact (congrArg (M.pull.map i p) (h0 (a r p, LiftLog f c p) h1.1 h2)).trans (map_zero _)

theorem secOn_d (I : SheafComplex k X) (A : Set (X × ℂ)) (i : ℤ) (s : ∀ c : X × ℂ, I.V i c.1)
    (hs : On I Prod.fst A i s) : On I Prod.fst A (i+1) (fun c => I.d i c.1 (s c)) := by
  intro y hy
  obtain ⟨t, ht, h⟩ := hs y hy
  exact ⟨fun x => I.d i x (t x), I.differential i _ t ht,
    h.mono fun z hz => congrArg (I.d i z.1) hz⟩

/-- `On` only sees the values on the set. -/
theorem cn_on_congr {F : SheafComplex k X} {A : Set (X × ℂ)} {i : ℤ} {s t : ∀ c : X × ℂ, F.V i c.1}
    (hs : On F Prod.fst A i s) (h : ∀ c ∈ A, t c = s c) : On F Prod.fst A i t := by
  intro y hy
  obtain ⟨u, hu, h1⟩ := hs y hy
  refine ⟨u, hu, ?_⟩
  filter_upwards [h1, self_mem_nhdsWithin] with z h2 h3
  exact (h z h3).trans h2

open Classical in
/-- The cone differential `(s, t) ↦ (-ds, S s + dt)`; the second component is cut off
outside the cover so that `d ∘ d = 0` holds on the nose. -/
noncomputable def coneD (M : Specialization r I J K) {f : X → ℂ} {Y : Set X} {q q' : X → B}
    (hB : Base r f Y q q') (i : ℤ) : ConeG I K f Y i →+ ConeG I K f Y (i+1) where
  toFun p := (⟨fun c => -I.d (i+1) c.1 (p.1.1 c),
      (secOn I (Cov f Y) (i+1+1)).neg_mem (secOn_d I (Cov f Y) (i+1) p.1.1 p.1.2)⟩,
    ⟨fun c => if c ∈ Cov f Y then
      Transfer M (LiftLog f) (i+1) p.1.1 c + K.d i c.1 (p.2.1 c) else 0,
      cn_on_congr ((secOn K (Cov f Y) (i+1)).add_mem (transfer_on M hB (i+1) p.1.1 p.1.2).1
        (secOn_d K (Cov f Y) i p.2.1 p.2.2)) fun _ hc => if_pos hc⟩)
  map_zero' := by
    refine Prod.ext (Subtype.ext (funext fun c => ?_)) (Subtype.ext (funext fun c => ?_))
    · change -I.d (i+1) c.1 0 = 0
      rw [map_zero, neg_zero]
    · change (if c ∈ Cov f Y then
        Transfer M (LiftLog f) (i+1) 0 c + K.d i c.1 0 else 0) = 0
      rw [map_zero, map_zero, Pi.zero_apply, add_zero, ite_self]
  map_add' := by
    intro s t
    refine Prod.ext (Subtype.ext (funext fun c => ?_)) (Subtype.ext (funext fun c => ?_))
    · change -I.d (i+1) c.1 (s.1.1 c + t.1.1 c) =
        -I.d (i+1) c.1 (s.1.1 c) + -I.d (i+1) c.1 (t.1.1 c)
      rw [map_add, neg_add]
    · change (if c ∈ Cov f Y then
        Transfer M (LiftLog f) (i+1) (s.1.1 + t.1.1) c + K.d i c.1 (s.2.1 c + t.2.1 c) else 0) =
        (if c ∈ Cov f Y then
          Transfer M (LiftLog f) (i+1) s.1.1 c + K.d i c.1 (s.2.1 c) else 0) +
        (if c ∈ Cov f Y then
          Transfer M (LiftLog f) (i+1) t.1.1 c + K.d i c.1 (t.2.1 c) else 0)
      split_ifs
      · rw [map_add, map_add, Pi.add_apply]
        exact add_add_add_comm _ _ _ _
      · rw [add_zero]

/-- The second component of the cone differential on the cover. -/
theorem cn_coneD_snd (M : Specialization r I J K) {f : X → ℂ} {Y : Set X} {q q' : X → B}
    (hB : Base r f Y q q') (i : ℤ) (p : ConeG I K f Y i) {c : X × ℂ} (hc : c ∈ Cov f Y) :
    (coneD M hB i p).2.1 c = Transfer M (LiftLog f) (i+1) p.1.1 c + K.d i c.1 (p.2.1 c) :=
  if_pos hc

/-- The cone of `q_* I → q'_* K` as a complex over `B`. -/
noncomputable def cone (M : Specialization r I J K) {f : X → ℂ} {Y : Set X} {q q' : X → B}
    (hB : Base r f Y q q') : Sys B where
  G := ConeG I K f Y
  d := coneD M hB
  dd := by
    intro i p
    refine Prod.ext (Subtype.ext (funext fun c => ?_)) (Subtype.ext (funext fun c => ?_))
    · change -I.d (i+1+1) c.1 (-I.d (i+1) c.1 (p.1.1 c)) = 0
      rw [map_neg, neg_neg]
      exact I.dd (i+1) c.1 _
    · by_cases hc : c ∈ Cov f Y
      · refine (cn_coneD_snd M hB (i+1) (coneD M hB i p) hc).trans ?_
        rw [cn_coneD_snd M hB i p hc, map_add, (transfer_on M hB (i+1) p.1.1 p.1.2).2 c hc]
        have h1 : Transfer M (LiftLog f) (i+1+1) (coneD M hB i p).1.1 c =
            -Transfer M (LiftLog f) (i+1+1) (fun c => I.d (i+1) c.1 (p.1.1 c)) c := by
          have h2 : (coneD M hB i p).1.1 = -(fun c : X × ℂ => I.d (i+1) c.1 (p.1.1 c)) := rfl
          rw [h2, map_neg]
          rfl
        have h3 : K.d (i+1) c.1 (K.d i c.1 (p.2.1 c)) = 0 := K.dd i c.1 _
        rw [h1, h3, add_zero]
        exact neg_add_cancel _
      · exact if_neg hc
  bdd := by
    obtain ⟨b₁, h₁⟩ := I.boundedBelow
    obtain ⟨b₂, h₂⟩ := K.boundedBelow
    refine ⟨min b₁ b₂ - 1, fun i hi p => ?_⟩
    have h3 := min_le_left b₁ b₂
    have h4 := min_le_right b₁ b₂
    exact Prod.ext
      (Subtype.ext (funext fun c => (h₁ (i+1) (by linarith) c.1).elim _ _))
      (Subtype.ext (funext fun c => (h₂ i (by linarith) c.1).elim _ _))
  N i z := {
    carrier := {p | ∃ U ∈ 𝓝 z, (∀ c ∈ Cov f Y, q c.1 ∈ U → p.1.1 c = 0) ∧
      ∀ c ∈ Cov f Y, q' c.1 ∈ U → p.2.1 c = 0}
    zero_mem' := ⟨univ, univ_mem, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    add_mem' := by
      rintro s t ⟨U, hU, h1, h2⟩ ⟨V, hV, h3, h4⟩
      refine ⟨U ∩ V, inter_mem hU hV, fun c hc hq => ?_, fun c hc hq => ?_⟩
      · change s.1.1 c + t.1.1 c = 0
        rw [h1 c hc hq.1, h3 c hc hq.2, add_zero]
      · change s.2.1 c + t.2.1 c = 0
        rw [h2 c hc hq.1, h4 c hc hq.2, add_zero]
    neg_mem' := by
      rintro s ⟨U, hU, h1, h2⟩
      refine ⟨U, hU, fun c hc hq => ?_, fun c hc hq => ?_⟩
      · change -s.1.1 c = 0
        rw [h1 c hc hq, neg_zero]
      · change -s.2.1 c = 0
        rw [h2 c hc hq, neg_zero] }
  open_N := by
    intro i s
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨U, hU, h⟩
    filter_upwards [eventually_mem_nhds_iff.2 hU] with z' hz'
    exact ⟨U, hz', h⟩
  d_N := by
    rintro i z s ⟨U, hU, h1, h2⟩
    refine ⟨interior U, interior_mem_nhds.2 hU, fun c hc hq => ?_, fun c hc hq => ?_⟩
    · change -I.d (i+1) c.1 (s.1.1 c) = 0
      rw [h1 c hc (interior_subset hq), map_zero, neg_zero]
    · refine (cn_coneD_snd M hB i s hc).trans ?_
      rw [h2 c hc (interior_subset hq), map_zero, add_zero]
      exact transfer_local M hB (i+1) s.1.1 s.1.2 (interior U) isOpen_interior
        (fun c hc hq => h1 c hc (interior_subset hq)) c hc hq

open Classical in
/-- Gluing over the base, for a complex that is flabby along the exponential cover. -/
theorem cn_glue {F : SheafComplex k X} {f : X → ℂ} (hf : Continuous f) {Y : Set X}
    (hY : IsOpen Y) {q : X → B} (hq : ∀ v ∈ Y, f v ≠ 0 → ContinuousAt q v)
    (hF : FlabbyAlong F Prod.fst (Cover f)) (i : ℤ) {ι : Type} (W : ι → Set B)
    (hW : ∀ j, IsOpen (W j)) (s : ι → ∀ c : X × ℂ, F.V i c.1)
    (hs : ∀ j, On F Prod.fst (Cov f Y) i (s j))
    (h : ∀ j j', ∀ c ∈ Cov f Y, q c.1 ∈ W j ∩ W j' → s j c = s j' c) :
    ∃ t, On F Prod.fst (Cov f Y) i t ∧ ∀ j, ∀ c ∈ Cov f Y, q c.1 ∈ W j → t c = s j c := by
  let O : Set (X × ℂ) := {p | p.1 ∈ Y ∧ f p.1 ≠ 0 ∧ ∃ j, q p.1 ∈ W j}
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨h1, h2, j, h3⟩
    have e1 : ∀ᶠ v in 𝓝 p.1, v ∈ Y ∧ f v ≠ 0 ∧ ∃ j, q v ∈ W j := by
      filter_upwards [hY.mem_nhds h1, hf.continuousAt.eventually_ne h2,
        (hq p.1 h1 h2).eventually ((hW j).mem_nhds h3)] with v h4 h5 h6
      exact ⟨h4, h5, j, h6⟩
    exact (continuous_fst.tendsto p).eventually e1
  let g : ∀ c : X × ℂ, F.V i c.1 := fun c =>
    if hc : ∃ j, q c.1 ∈ W j then s hc.choose c else 0
  have hg : ∀ j, ∀ c ∈ Cov f Y, q c.1 ∈ W j → g c = s j c := by
    intro j c hc hj
    have hex : ∃ j, q c.1 ∈ W j := ⟨j, hj⟩
    have h1 : g c = s hex.choose c := dif_pos hex
    rw [h1]
    exact h _ _ c hc ⟨hex.choose_spec, hj⟩
  have hsub : Cover f ∩ O ⊆ Cov f Y := fun c hc => ⟨hc.1, hc.2.1⟩
  have hgO : On F Prod.fst (Cover f ∩ O) i g := by
    rintro c ⟨hc, h1, h2, j, h3⟩
    obtain ⟨t, ht, h4⟩ := hs j c ⟨hc, h1⟩
    refine ⟨t, ht, ?_⟩
    have e1 : ∀ᶠ c' in 𝓝[Cover f ∩ O] c, q c'.1 ∈ W j :=
      ((continuous_fst.tendsto c).eventually
        ((hq c.1 h1 h2).eventually ((hW j).mem_nhds h3))).filter_mono nhdsWithin_le_nhds
    filter_upwards [e1, h4.filter_mono (nhdsWithin_mono _ hsub), self_mem_nhdsWithin]
      with c' h5 h6 h7
    exact (hg j c' (hsub h7) h5).trans h6
  obtain ⟨t, ht, htg⟩ := hF i O hO g hgO
  refine ⟨t, fun c hc => ?_, fun j c hc hj => ?_⟩
  · obtain ⟨u, hu, h1⟩ := ht c hc.1
    exact ⟨u, hu, h1.filter_mono (nhdsWithin_mono _ fun _ h => h.1)⟩
  · exact (htg c ⟨hc.1, hc.2, cn_cover_ne hc.1, j, hj⟩).trans (hg j c hc hj)

theorem cone_flab (M : Specialization r I J K) {f : X → ℂ} {Y : Set X} {q q' : X → B}
    (hB : Base r f Y q q') (hI : FlabbyAlong I Prod.fst (Cover f))
    (hK : FlabbyAlong K Prod.fst (Cover f)) : (cone M hB).Flab := by
  intro i ι W s hW hs
  obtain ⟨t₁, h1, h2⟩ := cn_glue hB.cont_f hB.open_Y hB.cont_q hI (i+1) W hW
    (fun j => (s j).1.1) (fun j => (s j).1.2) (fun j j' c hc hj => by
      obtain ⟨U, hU, h3, -⟩ := hs j j' (q c.1) hj
      exact sub_eq_zero.1 (h3 c hc (mem_of_mem_nhds hU)))
  obtain ⟨t₂, h3, h4⟩ := cn_glue hB.cont_f hB.open_Y hB.cont_q' hK i W hW
    (fun j => (s j).2.1) (fun j => (s j).2.2) (fun j j' c hc hj => by
      obtain ⟨U, hU, -, h5⟩ := hs j j' (q' c.1) hj
      exact sub_eq_zero.1 (h5 c hc (mem_of_mem_nhds hU)))
  exact ⟨(⟨t₁, h1⟩, ⟨t₂, h3⟩), fun j z hz => ⟨W j, (hW j).mem_nhds hz,
    fun c hc hj => sub_eq_zero.2 (h2 j c hc hj), fun c hc hj => sub_eq_zero.2 (h4 j c hc hj)⟩⟩

section HI

/-- A chain map `φ : A → B` of systems on `M` and `P`, where the box `D z` over `z ∈ M` is placed
in `P` by `pt z`, and `φ` is a quasi-isomorphism at the points of the boxes. -/
structure HIMor {M P : Type} [TopologicalSpace M] [TopologicalSpace P] (A : Sys M) (B : Sys P)
    (φ : ∀ i, A.G i →+ B.G i) (pt : M → (Fin 2 → ℝ) → P) (D : M → Set (Fin 2 → ℝ)) : Prop where
  comm : ∀ i s, φ (i+1) (A.d i s) = B.d i (φ i s)
  cont : Continuous fun q : M × (Fin 2 → ℝ) => pt q.1 q.2
  ptinj : ∀ z, Function.Injective (pt z)
  graph : IsClosed {q : M × (Fin 2 → ℝ) | q.2 ∈ D q.1}
  bdd : ∃ K, IsCompact K ∧ ∀ z, D z ⊆ K
  sep : ∀ z z' u u', u ∈ D z → u' ∈ D z' → pt z u = pt z' u' → z = z'
  loc : ∀ z, ∀ u ∈ D z, ∀ i s, s ∈ A.N i z → φ i s ∈ B.N i (pt z u)
  inj : ∀ z, ∀ u ∈ D z, ∀ i (s : A.G (i+1)), A.d (i+1) s ∈ A.N _ z →
    B.Bd (pt z u) (φ _ s) → A.Bd z s
  surj : ∀ z, ∀ u ∈ D z, ∀ i (t : B.G (i+1)), B.d (i+1) t ∈ B.N _ (pt z u) →
    ∃ s : A.G (i+1), A.d (i+1) s ∈ A.N _ z ∧ B.Bd (pt z u) (t - φ _ s)

section abs
variable {M P : Type} [TopologicalSpace M] [TopologicalSpace P] {A : Sys M} {B : Sys P}
    {φ : ∀ i, A.G i →+ B.G i} {pt : M → (Fin 2 → ℝ) → P} {D : M → Set (Fin 2 → ℝ)}

/-- The cone differential. -/
def hiCD (A : Sys M) (B : Sys P) (φ : ∀ i, A.G i →+ B.G i) (i : ℤ) :
    A.G (i+1) × B.G i →+ A.G (i+1+1) × B.G (i+1) where
  toFun x := (-A.d (i+1) x.1, φ (i+1) x.1 + B.d i x.2)
  map_zero' := by simp
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, map_add]; abel
    · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel

/-- The cone of `φ` with supports in the boxes. -/
def hiCone (h : HIMor A B φ pt D) : Sys M where
  G i := A.G (i+1) × B.G i
  d i := hiCD A B φ i
  dd i s := by
    refine Prod.ext ?_ ?_
    · simp [hiCD, A.dd]
    · simp [hiCD, B.dd, h.comm]
  bdd := by
    obtain ⟨b, hb⟩ := A.bdd
    obtain ⟨c, hc⟩ := B.bdd
    refine ⟨min b c - 1, fun i hi s => ?_⟩
    have h1 := min_le_left b c
    have h2 := min_le_right b c
    exact Prod.ext (hb _ (by omega) _) (hc _ (by omega) _)
  N i z := {
    carrier := {x | x.1 ∈ A.N (i+1) z ∧ ∀ u ∈ D z, x.2 ∈ B.N i (pt z u)}
    zero_mem' := ⟨(A.N _ z).zero_mem, fun u _ => (B.N _ _).zero_mem⟩
    add_mem' := fun h1 h2 => ⟨(A.N _ z).add_mem h1.1 h2.1,
      fun u hu => (B.N _ _).add_mem (h1.2 u hu) (h2.2 u hu)⟩
    neg_mem' := fun h1 => ⟨(A.N _ z).neg_mem h1.1, fun u hu => (B.N _ _).neg_mem (h1.2 u hu)⟩ }
  open_N i s := by
    refine (A.open_N (i+1) s.1).inter ?_
    obtain ⟨K, hK, hDK⟩ := h.bdd
    have hcl : IsClosed {q : M × (Fin 2 → ℝ) | q.2 ∈ D q.1 ∧ s.2 ∉ B.N i (pt q.1 q.2)} :=
      h.graph.inter ((B.open_N i s.2).preimage h.cont).isClosed_compl
    change IsOpen {z | ∀ u ∈ D z, s.2 ∈ B.N i (pt z u)}
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨U, V, hU, -, hzU, hKV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := z)) hK
      hcl.isOpen_compl (by
        rintro ⟨z', u⟩ ⟨hz', hu⟩ ⟨h1, h2⟩
        simp only [mem_singleton_iff] at hz'
        subst hz'
        exact h2 (hz u h1))
    filter_upwards [hU.mem_nhds (hzU rfl)] with z' hz' u hu
    by_contra hcon
    exact hUV (mk_mem_prod hz' (hKV (hDK z' hu))) ⟨hu, hcon⟩
  d_N i z s hs := ⟨(A.N _ z).neg_mem (A.d_N _ z _ hs.1), fun u hu =>
    (B.N _ _).add_mem (h.loc z u hu _ _ hs.1) (B.d_N _ _ _ (hs.2 u hu))⟩

theorem hiCone_soft (h : HIMor A B φ pt D) (hA : A.Soft) (hB : B.Soft) : (hiCone h).Soft := by
  intro i C₁ C₂ h₁ h₂ s₁ s₂ hs
  obtain ⟨r, hr1, hr2⟩ := hA (i+1) C₁ C₂ h₁ h₂ s₁.1 s₂.1 (fun z hz => (hs z hz).1)
  obtain ⟨K, hK, hDK⟩ := h.bdd
  have hZ : ∀ C : Set M, IsCompact C → IsCompact ((fun q : M × (Fin 2 → ℝ) => pt q.1 q.2) ''
      ((C ×ˢ K) ∩ {q | q.2 ∈ D q.1})) :=
    fun C hC => ((hC.prod hK).inter_right h.graph).image h.cont
  obtain ⟨t, ht1, ht2⟩ := hB i _ _ (hZ C₁ h₁) (hZ C₂ h₂) s₁.2 s₂.2 (by
    rintro _ ⟨⟨⟨z, u⟩, ⟨⟨hz, -⟩, hu⟩, rfl⟩, ⟨⟨z', u'⟩, ⟨⟨hz', -⟩, hu'⟩, he⟩⟩
    have hzz : z' = z := h.sep _ _ _ _ hu' hu he
    subst hzz
    exact (hs z' ⟨hz, hz'⟩).2 u hu)
  exact ⟨(r, t), fun z hz => ⟨hr1 z hz, fun u hu => ht1 _ ⟨(z, u), ⟨⟨hz, hDK z hu⟩, hu⟩, rfl⟩⟩,
    fun z hz => ⟨hr2 z hz, fun u hu => ht2 _ ⟨(z, u), ⟨⟨hz, hDK z hu⟩, hu⟩, rfl⟩⟩⟩

theorem hiCone_exAt (h : HIMor A B φ pt D) (hB : B.Soft) {z : M} {α β : Fin 2 → ℝ} (hαβ : α ≤ β)
    (hDz : D z = Icc α β) : (hiCone h).ExAt z := by
  have hcz : Continuous (pt z) := h.cont.comp (by fun_prop : Continuous fun u => (z, u))
  have hD : ∀ u ∈ Icc α β, u ∈ D z := fun u hu => by rw [hDz]; exact hu
  let E : ∀ i, AddSubgroup ((B.pull (pt z) hcz).G (i+1)) := fun i =>
    ((A.N (i+1+1) z).comap (A.d (i+1))).map (φ (i+1))
  have hE : (B.pull (pt z) hcz).Frame (Icc α β) E := by
    refine ⟨?_, ?_, ?_⟩
    · rintro i _ ⟨s, hs, rfl⟩ u hu
      change B.d (i+1) (φ (i+1) s) ∈ B.N _ (pt z u)
      rw [← h.comm]
      exact h.loc z u (hD u hu) _ _ hs
    · intro i u hu t ht
      obtain ⟨s, hs, hst⟩ := h.surj z u (hD u hu) i t ht
      exact ⟨_, ⟨s, hs, rfl⟩, hst⟩
    · rintro i _ ⟨s, hs, rfl⟩ u hu hbd u' hu'
      obtain ⟨σ, hσ⟩ := h.inj z u (hD u hu) i s hs hbd
      refine ⟨φ i σ, ?_⟩
      change φ (i+1) s - B.d i (φ i σ) ∈ B.N _ (pt z u')
      rw [← h.comm, ← map_sub]
      exact h.loc z u' (hD u' hu') _ _ hσ
  intro i x hx
  have hα : α ∈ D z := hD α (left_mem_Icc.2 hαβ)
  have hx1 : A.d (i+1+1) x.1 ∈ A.N _ z := by
    have := (A.N _ z).neg_mem hx.1
    change - -A.d (i+1+1) x.1 ∈ A.N _ z at this
    simpa using this
  have hx2 : ∀ u ∈ D z, φ (i+1+1) x.1 + B.d (i+1) x.2 ∈ B.N _ (pt z u) := hx.2
  obtain ⟨σ, hσ⟩ := h.inj z α hα (i+1) x.1 hx1 ⟨-x.2, by
    have := hx2 α hα
    simpa using this⟩
  have h1 : ∀ u ∈ Icc α β, B.d (i+1) (x.2 + φ (i+1) σ) ∈ B.N _ (pt z u) := by
    intro u hu
    have := (B.N _ _).sub_mem (hx2 u (hD u hu)) (h.loc z u (hD u hu) _ _ hσ)
    have h4 : B.d (i+1) (x.2 + φ (i+1) σ) =
        (φ (i+1+1) x.1 + B.d (i+1) x.2) - φ (i+1+1) (x.1 - A.d (i+1) σ) := by
      rw [map_sub, h.comm, map_add]; abel
    rw [h4]; exact this
  obtain ⟨_, ⟨s', hs', rfl⟩, τ, hτ⟩ := (Sys.box_compact (Sys.pull_soft hB (pt z) hcz (h.ptinj z))
    hαβ hE i).1 (x.2 + φ (i+1) σ) h1
  refine ⟨(-σ + s', τ), ⟨?_, ?_⟩⟩
  · have h5 : (x - (hiCone h).d i (-σ + s', τ)).1 = (x.1 - A.d (i+1) σ) + A.d (i+1) s' := by
      change x.1 - -A.d (i+1) (-σ + s') = _
      rw [map_add, map_neg]; abel
    rw [h5]; exact (A.N _ z).add_mem hσ hs'
  · intro u hu
    have h5 : (x - (hiCone h).d i (-σ + s', τ)).2 =
        x.2 + φ (i+1) σ - φ (i+1) s' - B.d i τ := by
      change x.2 - (φ (i+1) (-σ + s') + B.d i τ) = _
      rw [map_add, map_neg]; abel
    rw [h5]; exact hτ u (by rw [← hDz]; exact hu)

/-- Homotopy invariance: the cone is exact on a region exhausted by compact families of boxes. -/
theorem hi_exhaust [T3Space M] (hA : A.Flab) (hB : B.Flab) (hB' : B.Soft)
    {D : ℕ → M → Set (Fin 2 → ℝ)} (h : ∀ m, HIMor A B φ pt (D m)) {C O : ℕ → Set M}
    {Q : ℕ → Set P} (hC : ∀ m, IsCompact (C m)) (hCm : ∀ m, C m ⊆ C (m+1))
    (hDm : ∀ m z, D m z ⊆ D (m+1) z)
    (hbox : ∀ m, ∀ z ∈ C m, ∃ α β, α ≤ β ∧ D m z = Icc α β)
    (hO : ∀ m, IsOpen (O m)) (hOC : ∀ m, ∀ z ∈ O m, z ∈ C m ∨ ∀ i s, s ∈ A.N i z)
    (hQ : ∀ m, IsOpen (Q m)) (hQD : ∀ m, ∀ p ∈ Q m, ∃ z ∈ O m, z ∈ C m ∧ ∃ u ∈ D m z, pt z u = p)
    (i : ℤ) (x : A.G (i+1+1) × B.G (i+1))
    (hx1 : ∀ m, ∀ z ∈ C m, A.d _ x.1 ∈ A.N _ z)
    (hx2 : ∀ m, ∀ z ∈ C m, ∀ u ∈ D m z, φ _ x.1 + B.d _ x.2 ∈ B.N _ (pt z u)) :
    ∃ y : A.G (i+1) × B.G i, (∀ m, ∀ z ∈ O m, x.1 + A.d _ y.1 ∈ A.N _ z) ∧
      ∀ m, ∀ p ∈ Q m, x.2 - φ _ y.1 - B.d _ y.2 ∈ B.N _ p := by
  have hA' : A.Soft := hA.soft
  have ex : ∀ m (i : ℤ) (x : A.G (i+1+1) × B.G (i+1)),
      (∀ z ∈ C m, hiCD A B φ (i+1) x ∈ (hiCone (h m)).N _ z) →
      ∃ y : A.G (i+1) × B.G i, ∀ z ∈ C m, x - hiCD A B φ i y ∈ (hiCone (h m)).N _ z := by
    intro m i x hx
    exact Sys.exact_compact (hiCone_soft (h m) hA' hB') (C := C m) (fun z hz => by
      obtain ⟨α, β, h1, h2⟩ := hbox m z hz
      exact hiCone_exAt (h m) hB' h1 h2) i (C m) Subset.rfl (hC m) x hx
  have hN : ∀ m (i : ℤ) z (x : A.G (i+1) × B.G i), x ∈ (hiCone (h (m+1))).N i z →
      x ∈ (hiCone (h m)).N i z := fun m i z x hx => ⟨hx.1, fun u hu => hx.2 u (hDm m z hu)⟩
  have hx : ∀ m, ∀ z ∈ C m, hiCD A B φ (i+1) x ∈ (hiCone (h m)).N _ z := fun m z hz =>
    ⟨(A.N _ z).neg_mem (hx1 m z hz), hx2 m z hz⟩
  have hdd : ∀ (i : ℤ) (y : A.G (i+1) × B.G i), hiCD A B φ (i+1) (hiCD A B φ i y) = 0 :=
    fun i y => (hiCone (h 0)).dd i y
  let T : ℕ → Type := fun m => {y : A.G (i+1) × B.G i //
    ∀ z ∈ C m, x - hiCD A B φ i y ∈ (hiCone (h m)).N _ z}
  have step : ∀ m (y : T m), ∃ y' : T (m+1), ∀ z ∈ C m, y'.1 - y.1 ∈ (hiCone (h m)).N _ z := by
    intro m y
    obtain ⟨y'', hy''⟩ := ex (m+1) i x (hx (m+1))
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
    obtain ⟨w, hw⟩ := ex m j (y'' - y.1) (fun z hz => by
      have := ((hiCone (h m)).N _ z).sub_mem (y.2 z hz) (hN _ _ _ _ (hy'' z (hCm m hz)))
      have he : hiCD A B φ (j+1) (y'' - y.1) = (x - hiCD A B φ (j+1) y.1) -
          (x - hiCD A B φ (j+1) y'') := by rw [map_sub]; abel
      rw [he]; exact this)
    refine ⟨⟨y'' - hiCD A B φ j w, fun z hz => ?_⟩, fun z hz => ?_⟩
    · rw [map_sub, hdd, sub_zero]; exact hy'' z hz
    · have := hw z hz
      have he : y'' - hiCD A B φ j w - y.1 = y'' - y.1 - hiCD A B φ j w := by abel
      rw [he]; exact this
  choose f hf using step
  let g : ∀ n, T n := fun n => Nat.rec ⟨_, (ex 0 i x (hx 0)).choose_spec⟩ (fun n σ => f n σ) n
  have hg : ∀ n, ∀ z ∈ C n, (g (n+1)).1 - (g n).1 ∈ (hiCone (h n)).N _ z := fun n => hf n (g n)
  have hCm' : ∀ n m, n ≤ m → C n ⊆ C m := fun n m h => monotone_nat_of_le_succ hCm h
  have hDm' : ∀ z n m, n ≤ m → D n z ⊆ D m z := fun z n m h =>
    monotone_nat_of_le_succ (f := fun n => D n z) (fun n => hDm n z) h
  have hg' : ∀ n k, ∀ z ∈ C n, (g (n+k)).1 - (g n).1 ∈ (hiCone (h n)).N _ z := by
    intro n k
    induction k with
    | zero =>
      intro z _
      have h0 : (g (n+0)).1 - (g n).1 = 0 := sub_self _
      rw [h0]; exact ((hiCone (h n)).N _ z).zero_mem
    | succ k ih =>
      intro z hz
      have h1 := hg (n+k) z (hCm' n _ (by omega) hz)
      have h2 : (g (n+k+1)).1 - (g (n+k)).1 ∈ (hiCone (h n)).N _ z :=
        ⟨h1.1, fun u hu => h1.2 u (hDm' z n _ (by omega) hu)⟩
      have := ((hiCone (h n)).N _ z).add_mem h2 (ih z hz)
      have he : (g (n+(k+1))).1 - (g n).1 = ((g (n+k+1)).1 - (g (n+k)).1) +
          ((g (n+k)).1 - (g n).1) :=
        (sub_add_sub_cancel (g (n+k+1)).1 (g (n+k)).1 (g n).1).symm
      rw [he]; exact this
  obtain ⟨r1, hr1⟩ := hA (i+1) ℕ O (fun n => (g n).1.1) hO (by
    intro a b z hz
    rcases hOC a z hz.1 with hza | hza
    swap
    · exact hza _ _
    rcases hOC b z hz.2 with hzb | hzb
    swap
    · exact hzb _ _
    rcases le_total a b with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have := (A.N _ z).neg_mem (hg' a k z hza).1
      change -((g (a+k)).1.1 - (g a).1.1) ∈ A.N _ z at this
      rwa [neg_sub] at this
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (hg' b k z hzb).1)
  obtain ⟨r2, hr2⟩ := hB i ℕ Q (fun n => (g n).1.2) hQ (by
    intro a b p hp
    obtain ⟨z, -, hza, u, hu, rfl⟩ := hQD a p hp.1
    obtain ⟨z', -, hzb, u', hu', he⟩ := hQD b _ hp.2
    rcases le_total a b with hab | hab
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      have := (B.N _ (pt z u)).neg_mem ((hg' a k z hza).2 u hu)
      change -((g (a+k)).1.2 - (g a).1.2) ∈ B.N _ (pt z u) at this
      rwa [neg_sub] at this
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [← he]
      exact (hg' b k z' hzb).2 u' hu')
  refine ⟨(r1, r2), fun m z hz => ?_, fun m p hp => ?_⟩
  · rcases hOC m z hz with hzC | hzC
    swap
    · exact hzC _ _
    have h1 : x.1 - -A.d (i+1) (g m).1.1 ∈ A.N _ z := ((g m).2 z hzC).1
    have := (A.N _ z).add_mem h1 (A.d_N _ z _ (hr1 m z hz))
    rw [map_sub, sub_neg_eq_add, add_add_sub_cancel] at this
    exact this
  · obtain ⟨z, hz, hzC, u, hu, rfl⟩ := hQD m p hp
    have h1 : x.2 - (φ (i+1) (g m).1.1 + B.d i (g m).1.2) ∈ B.N _ (pt z u) :=
      ((g m).2 z hzC).2 u hu
    have h2 := (h m).loc z u hu _ _ (hr1 m z hz)
    have h3 := B.d_N _ _ _ (hr2 m _ hp)
    have := (B.N _ _).sub_mem ((B.N _ _).sub_mem h1 h2) h3
    rw [map_sub, map_sub] at this
    have he : x.2 - φ (i+1) r1 - B.d i r2 = x.2 - (φ (i+1) (g m).1.1 + B.d i (g m).1.2) -
      (φ (i+1) r1 - φ (i+1) (g m).1.1) - (B.d i r2 - B.d i (g m).1.2) := by abel
    rw [he]; exact this

end abs

end HI
section HISheaf

section general
variable {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]

/-- Sections of the inverse image of `F` along `p` on `A`. -/
def hiOn (F : SheafComplex k X) (p : Y → X) (A : Set Y) (i : ℤ) :
    AddSubgroup (∀ y, F.V i (p y)) where
  carrier := {s | On F p A i s}
  zero_mem' := fun y _ => ⟨0, (F.localSections i _).zero_mem, Eventually.of_forall fun _ => rfl⟩
  add_mem' := by
    intro s t hs ht y hy
    obtain ⟨s', hs', h1⟩ := hs y hy
    obtain ⟨t', ht', h2⟩ := ht y hy
    refine ⟨s' + t', (F.localSections i _).add_mem hs' ht', ?_⟩
    filter_upwards [h1, h2] with z h3 h4
    simp [h3, h4]
  neg_mem' := by
    intro s hs y hy
    obtain ⟨s', hs', h1⟩ := hs y hy
    refine ⟨-s', (F.localSections i _).neg_mem hs', ?_⟩
    filter_upwards [h1] with z h3
    simp [h3]

variable {F : SheafComplex k X} {p : Y → X} {A : Set Y} {i : ℤ}

theorem hi_d {s : ∀ y, F.V i (p y)} (hs : On F p A i s) :
    On F p A (i+1) (fun y => F.d i (p y) (s y)) := by
  intro y hy
  obtain ⟨t, ht, h⟩ := hs y hy
  exact ⟨_, F.differential i _ t ht, h.mono fun z hz => by
    change F.d i (p z) (s z) = _
    rw [hz]⟩

theorem hi_zero (hp : Continuous p) {s : ∀ y, F.V i (p y)} (hs : On F p A i s) {y : Y}
    (hy : y ∈ A) (h0 : s y = 0) : ∀ᶠ z in 𝓝[A] y, s z = 0 := by
  obtain ⟨t, ht, h⟩ := hs y hy
  have h1 : t (p y) = 0 := by rw [← h.self_of_nhdsWithin hy]; exact h0
  have h2 := F.uniqueGerm i _ t ht h1
  filter_upwards [h, (hp.continuousWithinAt (s := A) (x := y)).eventually h2] with z h3 h4
  rw [h3, h4]

theorem hi_realize (hp : Continuous p) (hF : FlabbyAlong F p A) {y : Y} (hy : y ∈ A)
    (v : F.V i (p y)) : ∃ s, On F p A i s ∧ s y = v := by
  obtain ⟨t, ht, hv⟩ := F.realize i _ v
  obtain ⟨U, hUs, hUo, hyU⟩ := eventually_nhds_iff.1
    (hp.continuousAt.eventually (F.nearby i _ t ht))
  obtain ⟨s, hs, hst⟩ := hF i U hUo (fun z => t (p z))
    (fun z hz => ⟨t, hUs z hz.2, Eventually.of_forall fun _ => rfl⟩)
  exact ⟨s, hs, (hst y ⟨hy, hyU⟩).trans hv⟩

theorem hi_flab_open {F : SheafComplex k X} (hF : FlabbyAlong F id univ) {Ω : Set X}
    (hΩ : IsOpen Ω) : FlabbyAlong F id Ω := by
  intro i U hU s hs
  obtain ⟨t, ht, h⟩ := hF i (Ω ∩ U) (hΩ.inter hU) s (by rwa [univ_inter])
  refine ⟨t, fun y hy => ?_, fun y hy => h y ⟨mem_univ _, hy⟩⟩
  obtain ⟨t', ht', h'⟩ := ht y (mem_univ _)
  exact ⟨t', ht', nhdsWithin_mono _ (subset_univ _) h'⟩

theorem hi_sec {F : SheafComplex k X} {Ω : Set X} (hΩ : IsOpen Ω) {s : ∀ y, F.V i y}
    (hs : On F id Ω i s) {y : X} (hy : y ∈ Ω) : s ∈ F.localSections i y := by
  obtain ⟨t, ht, h⟩ := hs y hy
  rw [hΩ.nhdsWithin_eq hy] at h
  exact F.localAt i y t s (h.mono fun z hz => hz.symm) ht

/-- Sections on `A` as a system on `Y`. -/
def hiSys (F : SheafComplex k X) (p : Y → X) (A : Set Y) : Sys Y where
  G i := hiOn F p A i
  d i := {
    toFun := fun s => ⟨fun y => F.d i (p y) (s.1 y), hi_d s.2⟩
    map_zero' := Subtype.ext (funext fun y => map_zero _)
    map_add' := fun s t => Subtype.ext (funext fun y => map_add _ _ _) }
  dd i s := Subtype.ext (funext fun y => F.dd i _ _)
  bdd := by
    obtain ⟨b, hb⟩ := F.boundedBelow
    exact ⟨b, fun i hi s => Subtype.ext (funext fun y => by
      have := hb i hi (p y)
      exact Subsingleton.elim _ _)⟩
  N i z := {
    carrier := {s | ∀ᶠ y in 𝓝[A] z, s.1 y = 0}
    zero_mem' := by
      change ∀ᶠ y in 𝓝[A] z, (0 : F.V i (p y)) = 0
      exact Eventually.of_forall fun _ => rfl
    add_mem' := fun {s t} h1 h2 => by
      have h1' : ∀ᶠ y in 𝓝[A] z, s.1 y = 0 := h1
      have h2' : ∀ᶠ y in 𝓝[A] z, t.1 y = 0 := h2
      change ∀ᶠ y in 𝓝[A] z, s.1 y + t.1 y = 0
      filter_upwards [h1', h2'] with y h3 h4
      rw [h3, h4, add_zero]
    neg_mem' := fun {s} h1 => by
      have h1' : ∀ᶠ y in 𝓝[A] z, s.1 y = 0 := h1
      change ∀ᶠ y in 𝓝[A] z, -s.1 y = 0
      filter_upwards [h1'] with y h3
      rw [h3, neg_zero] }
  open_N i s := by
    change IsOpen {z | ∀ᶠ y in 𝓝[A] z, s.1 y = 0}
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact (eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 hz)).mono fun y hy =>
      eventually_nhdsWithin_iff.2 hy
  d_N i z s hs := by
    have h1' : ∀ᶠ y in 𝓝[A] z, s.1 y = 0 := hs
    change ∀ᶠ y in 𝓝[A] z, F.d i (p y) (s.1 y) = 0
    filter_upwards [h1'] with y hy
    rw [hy, map_zero]

theorem hiSys_flab (hF : FlabbyAlong F p A) : (hiSys F p A).Flab := by
  classical
  intro i ι W s hW hs
  let g : ∀ y, F.V i (p y) := fun y => if h : ∃ a, y ∈ W a then (s h.choose).1 y else 0
  have hg : ∀ a, ∀ y ∈ A ∩ W a, g y = (s a).1 y := by
    intro a y hy
    have h : ∃ a, y ∈ W a := ⟨a, hy.2⟩
    have h1 : g y = (s h.choose).1 y := dif_pos h
    have h2 : ∀ᶠ z in 𝓝[A] y, (s h.choose).1 z - (s a).1 z = 0 :=
      hs h.choose a y ⟨h.choose_spec, hy.2⟩
    have h3 := h2.self_of_nhdsWithin hy.1
    rw [h1]; exact sub_eq_zero.1 h3
  obtain ⟨t, ht, hts⟩ := hF i (⋃ a, W a) (isOpen_iUnion hW) g (by
    rintro y ⟨hyA, hyW⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 hyW
    obtain ⟨t, ht, h⟩ := (s a).2 y hyA
    refine ⟨t, ht, ?_⟩
    have h1 : ∀ᶠ z in 𝓝[A] y, z ∈ W a := mem_nhdsWithin_of_mem_nhds ((hW a).mem_nhds ha)
    have h2 : 𝓝[A ∩ ⋃ a, W a] y ≤ 𝓝[A] y := nhdsWithin_mono _ inter_subset_left
    filter_upwards [h2 h, h2 h1, self_mem_nhdsWithin] with z h3 h4 h5
    rw [hg a z ⟨h5.1, h4⟩, h3])
  refine ⟨⟨t, ht⟩, fun a z hz => ?_⟩
  change ∀ᶠ y in 𝓝[A] z, t y - (s a).1 y = 0
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hW a).mem_nhds hz), self_mem_nhdsWithin] with y h1 h2
  rw [hts y ⟨h2, mem_iUnion.2 ⟨a, h1⟩⟩, hg a y ⟨h2, h1⟩, sub_self]

end general

section res
variable {k X : Type} [Field k] [TopologicalSpace X] {r : ℂ → X → X} {I : SheafComplex k X}
  {J : SheafComplex k (X × ℂ)}

theorem hi_chain (R : Resolution I (a r) J) (i : ℤ) (p : X × ℂ) (v : I.V i (a r p)) :
    J.d i p (R.map i p v) = R.map (i+1) p (I.d i _ v) := by
  have h := ((R.quasi p).1 i (fun _ => v) trivial).2.2
  exact Filter.eventually_top.1 h ()

theorem hi_inj (R : Resolution I (a r) J) (i : ℤ) (p : X × ℂ) (v : I.V (i+1) (a r p))
    (hv : I.d (i+1) _ v = 0) (u : J.V i p) (h : J.d i p u = R.map (i+1) p v) :
    ∃ w, I.d i _ w = v := by
  obtain ⟨t, -, ht⟩ := ((R.quasi p).2 i).1 (fun _ => v)
    ⟨trivial, Filter.eventually_top.2 fun _ => hv⟩
    ⟨fun _ => u, trivial, Filter.eventually_top.2 fun _ => h⟩
  exact ⟨t (), Filter.eventually_top.1 ht ()⟩

theorem hi_surj (R : Resolution I (a r) J) (i : ℤ) (p : X × ℂ) (t : J.V (i+1) p)
    (ht : J.d (i+1) p t = 0) :
    ∃ v, I.d (i+1) (a r p) v = 0 ∧ ∃ u, J.d i p u = t - R.map (i+1) p v := by
  obtain ⟨s, hs, u, -, hu⟩ := ((R.quasi p).2 i).2 (fun _ => t)
    ⟨trivial, Filter.eventually_top.2 fun _ => ht⟩
  exact ⟨s (), Filter.eventually_top.1 hs.2 (), u (), Filter.eventually_top.1 hu ()⟩

/-- The point of `X × ℂ` over `z` with second coordinate `x`. -/
noncomputable def hiPt (r : ℂ → X → X) (z : X × ℂ) (x : Fin 2 → ℝ) : X × ℂ :=
  (r (Complex.exp (-((x 0 : ℂ) + x 1 * Complex.I))) z.1, (x 0 : ℂ) + x 1 * Complex.I)

/-- Pull back sections of `I` on `S` along `p ↦ (a r p, ζ p)` and map them to `J`. -/
noncomputable def hiPhi (R : Resolution I (a r) J) {S Ω : Set (X × ℂ)} {ζ : X × ℂ → ℂ}
    (hc : ContinuousOn (fun p => (a r p, ζ p)) Ω) (hS : ∀ p ∈ Ω, (a r p, ζ p) ∈ S) (i : ℤ) :
    (hiSys I Prod.fst S).G i →+ (hiSys J id Ω).G i where
  toFun s := ⟨fun p => R.map i p (s.1 (a r p, ζ p)), by
    intro p hp
    obtain ⟨t, ht, h⟩ := s.2 _ (hS p hp)
    refine ⟨_, R.sections i p t ht, ?_⟩
    have h1 : Tendsto (fun p => (a r p, ζ p)) (𝓝[Ω] p) (𝓝[S] (a r p, ζ p)) :=
      tendsto_nhdsWithin_iff.2 ⟨hc p hp, eventually_nhdsWithin_of_forall hS⟩
    filter_upwards [h1.eventually h] with q hq
    rw [hq]; rfl⟩
  map_zero' := Subtype.ext (funext fun p => map_zero _)
  map_add' s t := Subtype.ext (funext fun p => map_add _ _ _)

theorem hiMor (R : Resolution I (a r) J) (hr : Continuous fun p : ℂ × X => r p.1 p.2)
    {S Ω : Set (X × ℂ)} {ζ : X × ℂ → ℂ} (hI : FlabbyAlong I Prod.fst S)
    (hJ : FlabbyAlong J id Ω)
    (hc : ContinuousOn (fun p => (a r p, ζ p)) Ω) (hS : ∀ p ∈ Ω, (a r p, ζ p) ∈ S)
    {D : X × ℂ → Set (Fin 2 → ℝ)}
    (graph : IsClosed {q : (X × ℂ) × (Fin 2 → ℝ) | q.2 ∈ D q.1})
    (bdd : ∃ K, IsCompact K ∧ ∀ z, D z ⊆ K)
    (inS : ∀ z, ∀ u ∈ D z, hiPt r z u ∈ Ω ∧ (a r (hiPt r z u), ζ (hiPt r z u)) = z) :
    HIMor (hiSys I Prod.fst S) (hiSys J id Ω) (hiPhi R hc hS) (hiPt r) D where
  comm i s := Subtype.ext (funext fun p => (hi_chain R i p _).symm)
  cont := by
    unfold hiPt
    refine Continuous.prodMk (hr.comp (Continuous.prodMk ?_ ?_)) ?_ <;> fun_prop
  ptinj z u u' h := by
    have h1 := congrArg Prod.snd h
    simp only [hiPt] at h1
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp at h2 h3
    funext j
    fin_cases j
    · exact h2
    · exact h3
  graph := graph
  bdd := bdd
  sep z z' u u' hu hu' he := by rw [← (inS z u hu).2, ← (inS z' u' hu').2, he]
  loc z u hu i s hs := by
    obtain ⟨h1, h2⟩ := inS z u hu
    have ht : Tendsto (fun p => (a r p, ζ p)) (𝓝[Ω] (hiPt r z u))
        (𝓝[S] (a r (hiPt r z u), ζ (hiPt r z u))) :=
      tendsto_nhdsWithin_iff.2 ⟨hc _ h1, eventually_nhdsWithin_of_forall hS⟩
    rw [h2] at ht
    exact (ht.eventually hs).mono fun p hp => by
      change R.map i p (s.1 (a r p, ζ p)) = 0
      rw [hp, map_zero]
  inj z u hu i s hs := by
    rintro ⟨τ, hτ⟩
    obtain ⟨h1, h2⟩ := inS z u hu
    have hp : R.map (i+1) (hiPt r z u) (s.1 (a r (hiPt r z u), ζ (hiPt r z u))) -
      J.d i (hiPt r z u) (τ.1 (hiPt r z u)) = 0 := hτ.self_of_nhdsWithin h1
    have hd : I.d (i+1) _ (s.1 (a r (hiPt r z u), ζ (hiPt r z u))) = 0 := by
      have : ∀ᶠ c in 𝓝[S] (a r (hiPt r z u), ζ (hiPt r z u)), I.d (i+1) c.1 (s.1 c) = 0 := by
        rw [h2]; exact hs
      exact this.self_of_nhdsWithin (hS _ h1)
    obtain ⟨w, hw⟩ := hi_inj R i _ _ hd (τ.1 (hiPt r z u)) (sub_eq_zero.1 hp).symm
    obtain ⟨σ, hσ, hσw⟩ := hi_realize (F := I) continuous_fst hI (hS _ h1) w
    have h3 := hi_zero (F := I) continuous_fst
      (s - (hiSys I Prod.fst S).d i ⟨σ, hσ⟩).2 (hS _ h1) (by
        change s.1 _ - I.d i _ (σ _) = 0
        rw [hσw, hw, sub_self])
    rw [h2] at h3
    exact ⟨⟨σ, hσ⟩, h3⟩
  surj z u hu i t ht := by
    obtain ⟨h1, h2⟩ := inS z u hu
    have hd : J.d (i+1) (hiPt r z u) (t.1 (hiPt r z u)) = 0 := ht.self_of_nhdsWithin h1
    obtain ⟨v, hv, w, hw⟩ := hi_surj R i _ _ hd
    obtain ⟨s, hs, hsv⟩ := hi_realize (F := I) continuous_fst hI (hS _ h1) v
    obtain ⟨τ, hτ, hτw⟩ := hi_realize (F := J) (p := id) continuous_id hJ h1 w
    let t0 : ∀ p, J.V (i+1) p := t.1
    refine ⟨⟨s, hs⟩, ?_, ⟨τ, hτ⟩, ?_⟩
    · have h3 := hi_zero (F := I) continuous_fst (hi_d hs) (hS _ h1) (by rw [hsv, hv])
      rw [h2] at h3
      exact h3
    · exact hi_zero (F := J) (p := id) continuous_id
        (t - hiPhi R hc hS (i+1) ⟨s, hs⟩ - (hiSys J id Ω).d i ⟨τ, hτ⟩).2 h1 (by
          change t0 (hiPt r z u) - R.map (i+1) (hiPt r z u)
            (s (a r (hiPt r z u), ζ (hiPt r z u))) - J.d i (hiPt r z u) (τ (hiPt r z u)) = 0
          rw [hsv, hτw]
          exact sub_eq_zero.2 hw.symm)

end res

end HISheaf
section HIEnd
variable {X : Type} [TopologicalSpace X]

theorem hi_end {v : X} {P : X → Prop} (h : ∀ᶠ x in 𝓝 v, P x) (R : ℝ) :
    ∀ᶠ p : X × ℂ in comap b (𝓝 (v, 0)), P p.1 ∧ p.2.re < R := by
  have h2 : ∀ᶠ q : X × ℂ in 𝓝 (v, 0), ‖q.2‖ < Real.exp R :=
    (continuous_snd.norm.tendsto ((v, 0) : X × ℂ)).eventually
      (gt_mem_nhds (by simpa using Real.exp_pos R))
  filter_upwards [tendsto_comap.eventually ((h.prod_inl_nhds (0 : ℂ)).and h2)] with p hp
  refine ⟨hp.1, ?_⟩
  have h3 : ‖Complex.exp p.2‖ < Real.exp R := hp.2
  rw [Complex.norm_exp] at h3
  exact Real.exp_lt_exp.1 h3

theorem hi_end' {v : X} {P : X × ℂ → Prop} (h : ∀ᶠ p in comap b (𝓝 (v, 0)), P p) :
    ∃ B, IsOpen B ∧ v ∈ B ∧ ∃ R : ℝ, ∀ p : X × ℂ, p.1 ∈ B → p.2.re < R → P p := by
  rw [Filter.eventually_comap] at h
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, Real.log ε,
    fun p hp hR => ?_⟩
  refine hUV (mk_mem_prod (interior_subset hp) (hεV ?_) : (p.1, Complex.exp p.2) ∈ U ×ˢ V) p rfl
  rw [mem_ball_zero_iff, Complex.norm_exp]
  exact (Real.lt_log_iff_exp_lt hε).1 hR

theorem hi_end_open {v : X} {P : X × ℂ → Prop} (h : ∀ᶠ p in comap b (𝓝 (v, 0)), P p) :
    ∀ᶠ p in comap b (𝓝 (v, 0)), ∀ᶠ p' in 𝓝 p, P p' := by
  obtain ⟨B, hB, hvB, R, hR⟩ := hi_end' h
  filter_upwards [hi_end (hB.mem_nhds hvB) R] with p hp
  have h1 : IsOpen {p : X × ℂ | p.1 ∈ B ∧ p.2.re < R} :=
    (hB.preimage continuous_fst).inter
      (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const)
  exact eventually_of_mem (h1.mem_nhds hp) fun q hq => hR q hq.1 hq.2

end HIEnd

section HIGeo

/-- Compact boxes exhausting the end of the orbit. -/
structure HIGeo {X : Type} [TopologicalSpace X] (r : ℂ → X → X) (S : Set (X × ℂ)) (ζ : X × ℂ → ℂ)
    (Ω 𝓡 : Set (X × ℂ)) (L : Filter (X × ℂ)) (C : ℕ → Set (X × ℂ))
    (D : ℕ → X × ℂ → Set (Fin 2 → ℝ)) (O Q : ℕ → Set (X × ℂ)) : Prop where
  cpt : ∀ m, IsCompact (C m)
  Cmono : ∀ m, C m ⊆ C (m+1)
  Dmono : ∀ m z, D m z ⊆ D (m+1) z
  box : ∀ m, ∀ z ∈ C m, ∃ α β, α ≤ β ∧ D m z = Icc α β
  graph : ∀ m, IsClosed {q : (X × ℂ) × (Fin 2 → ℝ) | q.2 ∈ D m q.1}
  bdd : ∀ m, ∃ K, IsCompact K ∧ ∀ z, D m z ⊆ K
  inS : ∀ m z, ∀ u ∈ D m z, hiPt r z u ∈ Ω ∧ (a r (hiPt r z u), ζ (hiPt r z u)) = z
  reg : ∀ m, ∀ z ∈ C m, ∀ u ∈ D m z, hiPt r z u ∈ 𝓡
  Oo : ∀ m, IsOpen (O m)
  OC : ∀ m, O m ∩ S ⊆ C m
  Qo : ∀ m, IsOpen (Q m)
  QD : ∀ m, ∀ p ∈ Q m, p ∈ Ω ∧ (a r p, ζ p) ∈ O m ∧ ![p.2.re, p.2.im] ∈ D m (a r p, ζ p)
  cover : ∀ᶠ p in L, ∃ m, p ∈ Q m

theorem hi_solve {k X : Type} [Field k] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {r : ℂ → X → X} {I : SheafComplex k X} {J : SheafComplex k (X × ℂ)}
    (R : Resolution I (a r) J) (hr : Continuous fun p : ℂ × X => r p.1 p.2)
    (act : ∀ s t v, r s (r t v) = r (s * t) v) (one : ∀ v, r 1 v = v)
    {S Ω : Set (X × ℂ)} {ζ : X × ℂ → ℂ} (hI : FlabbyAlong I Prod.fst S) (hSc : IsClosed S)
    (hΩ : IsOpen Ω)
    (hc : ContinuousOn (fun p => (a r p, ζ p)) Ω) (hS : ∀ p ∈ Ω, (a r p, ζ p) ∈ S)
    {v : X}
    (geo : ∀ B, IsOpen B → v ∈ B → ∀ ρ : ℝ, ∃ C D O Q,
      HIGeo r S ζ Ω {p | p.1 ∈ B ∧ p.2.re < ρ} (comap b (𝓝 (v, 0))) C D O Q)
    (i : ℤ) (s : ∀ c : X × ℂ, I.V (i+1+1) c.1) (hs : On I Prod.fst S (i+1+1) s)
    (t : ∀ p, J.V (i+1) p) (ht : ∀ᶠ p in comap b (𝓝 (v, 0)), t ∈ J.localSections (i+1) p)
    (h1 : ∀ᶠ p in comap b (𝓝 (v, 0)), I.d (i+1+1) _ (s (a r p, ζ p)) = 0)
    (h2 : ∀ᶠ p in comap b (𝓝 (v, 0)), R.map (i+1+1) p (s (a r p, ζ p)) + J.d (i+1) p (t p) = 0) :
    ∃ σ, On I Prod.fst S (i+1) σ ∧ ∃ τ : ∀ p, J.V i p,
      (∀ᶠ p in comap b (𝓝 (v, 0)), τ ∈ J.localSections i p) ∧
      (∀ᶠ p in comap b (𝓝 (v, 0)), s (a r p, ζ p) + I.d (i+1) _ (σ (a r p, ζ p)) = 0) ∧
      ∀ᶠ p in comap b (𝓝 (v, 0)),
        t p = R.map (i+1) p (σ (a r p, ζ p)) + J.d i p (τ p) := by
  obtain ⟨B, hB, hvB, ρ, hρ⟩ := hi_end' (ht.and (h1.and h2))
  obtain ⟨C, D, O, Q, G⟩ := geo B hB hvB ρ
  have hJ : FlabbyAlong J id Ω := hi_flab_open R.flabby hΩ
  have hRo : IsOpen {p : X × ℂ | p.1 ∈ B ∧ p.2.re < ρ} :=
    (hB.preimage continuous_fst).inter
      (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const)
  obtain ⟨t', ht', htt⟩ : ∃ t' : ∀ p, J.V (i+1) p, On J id Ω (i+1) t' ∧
      ∀ p ∈ Ω ∩ {p : X × ℂ | p.1 ∈ B ∧ p.2.re < ρ}, t' p = t p := hJ (i+1) _ hRo t
    (fun p hp => ⟨t, (hρ p hp.2.1 hp.2.2).1, Eventually.of_forall fun _ => rfl⟩)
  have hz : ∀ m, ∀ z ∈ C m, ∃ u, u ∈ D m z := by
    intro m z hz
    obtain ⟨α, β, h3, h4⟩ := G.box m z hz
    exact ⟨α, by rw [h4]; exact left_mem_Icc.2 h3⟩
  obtain ⟨⟨σ, τ⟩, h3, h4⟩ := hi_exhaust (A := hiSys I Prod.fst S) (B := hiSys J id Ω)
    (φ := hiPhi R hc hS) (pt := hiPt r) (hiSys_flab hI) (hiSys_flab hJ) (hiSys_flab hJ).soft
    (D := D) (fun m => hiMor R hr hI hJ hc hS (G.graph m) (G.bdd m) (G.inS m))
    (C := C) (O := O) (Q := Q) G.cpt G.Cmono G.Dmono G.box G.Oo
    (fun m z hz => by
      by_cases hzS : z ∈ S
      · exact Or.inl (G.OC m ⟨hz, hzS⟩)
      · refine Or.inr fun i s => ?_
        change ∀ᶠ y in 𝓝[S] z, s.1 y = 0
        rw [eventually_nhdsWithin_iff]
        filter_upwards [hSc.isOpen_compl.mem_nhds hzS] with y hy hy'
        exact absurd hy' hy) G.Qo
    (fun m p hp => by
      obtain ⟨h5, h6, h7⟩ := G.QD m p hp
      refine ⟨_, h6, G.OC m ⟨h6, hS p h5⟩, _, h7, ?_⟩
      have h8 : ((![p.2.re, p.2.im] 0 : ℝ) : ℂ) + (![p.2.re, p.2.im] 1 : ℝ) * Complex.I = p.2 := by
        simp [Complex.re_add_im]
      unfold hiPt
      rw [h8]
      refine Prod.ext ?_ rfl
      change r _ (r _ _) = _
      rw [act, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one]) i
    (⟨s, hs⟩, ⟨t', ht'⟩) (by
      intro m z hz'
      obtain ⟨u, hu⟩ := hz m z hz'
      obtain ⟨h5, h6⟩ := G.inS m z u hu
      have h7 := G.reg m z hz' u hu
      have h8 := hi_zero (F := I) continuous_fst (hi_d hs) (hS _ h5) (hρ _ h7.1 h7.2).2.1
      rw [h6] at h8
      exact h8) (by
      intro m z hz' u hu
      obtain ⟨h5, h6⟩ := G.inS m z u hu
      have h7 := G.reg m z hz' u hu
      change ∀ᶠ p in 𝓝[Ω] (hiPt r z u), R.map (i+1+1) p (s (a r p, ζ p)) + J.d (i+1) p (t' p) = 0
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hRo.mem_nhds h7)]
        with p hp1 hp2
      rw [htt p ⟨hp1, hp2⟩]
      exact (hρ p hp2.1 hp2.2).2.2)
  refine ⟨σ.1, σ.2, τ.1, ?_, ?_, ?_⟩
  · filter_upwards [G.cover] with p hp
    obtain ⟨m, hm⟩ := hp
    exact hi_sec hΩ τ.2 (G.QD m p hm).1
  · filter_upwards [G.cover] with p hp
    obtain ⟨m, hm⟩ := hp
    obtain ⟨h5, h6, -⟩ := G.QD m p hm
    have h7 : ∀ᶠ c in 𝓝[S] (a r p, ζ p), s c + I.d (i+1) c.1 (σ.1 c) = 0 := h3 m _ h6
    exact h7.self_of_nhdsWithin (hS p h5)
  · filter_upwards [G.cover, hi_end (hB.mem_nhds hvB) ρ] with p hp hp'
    obtain ⟨m, hm⟩ := hp
    obtain ⟨h5, h6, -⟩ := G.QD m p hm
    have h7 : ∀ᶠ q in 𝓝[Ω] p, t' q - R.map (i+1) q (σ.1 (a r q, ζ q)) - J.d i q (τ.1 q) = 0 :=
      h4 m p hm
    have h8 := h7.self_of_nhdsWithin h5
    rw [htt p ⟨h5, hp'⟩, sub_sub] at h8
    exact sub_eq_zero.1 h8

end HIGeo
section HIStalk

/-- The domain of the logarithm used in `LiftLog`. -/
def hiDom {X : Type} (f : X → ℂ) (c : X × ℂ) : Set (X × ℂ) :=
  {p | f p.1 / f c.1 ∈ Complex.slitPlane}

section
variable {X : Type} [TopologicalSpace X] {r : ℂ → X → X} {f : X → ℂ} {c : X × ℂ}

omit [TopologicalSpace X] in
theorem hi_f0 (hc : c ∈ Cover f) : f c.1 ≠ 0 := by
  have h : f c.1 = Complex.exp c.2 := hc
  rw [h]; exact Complex.exp_ne_zero _

theorem hi_dom_open (hf : Continuous f) : IsOpen (hiDom f c) :=
  Complex.isOpen_slitPlane.preimage ((hf.comp continuous_fst).div_const _)

theorem hi_log_cont (hf : Continuous f) :
    ContinuousOn (fun p : X × ℂ => Complex.log (f p.1 / f c.1)) (hiDom f c) :=
  ContinuousOn.clog ((hf.comp continuous_fst).div_const _).continuousOn fun _ hp => hp

theorem hi_lift_cont (hr : Continuous fun p : ℂ × X => r p.1 p.2) (hf : Continuous f) :
    ContinuousOn (fun p => (a r p, LiftLog f c p)) (hiDom f c) := by
  refine ContinuousOn.prodMk ?_ ?_
  · exact (hr.comp ((Complex.continuous_exp.comp continuous_snd).prodMk
      continuous_fst)).continuousOn
  · exact (continuousOn_const.add (hi_log_cont hf)).add continuous_snd.continuousOn

omit [TopologicalSpace X] in
theorem hi_lift_maps (hom : ∀ t v, f (r t v) = t * f v) (hc : c ∈ Cover f) :
    ∀ p ∈ hiDom f c, (a r p, LiftLog f c p) ∈ Cover f := by
  intro p hp
  have h0 : f c.1 = Complex.exp c.2 := hc
  have h1 := hi_f0 hc
  have h2 : f p.1 / f c.1 ≠ 0 := Complex.slitPlane_ne_zero hp
  change f (r (Complex.exp p.2) p.1) = Complex.exp (c.2 + Complex.log (f p.1 / f c.1) + p.2)
  rw [hom, Complex.exp_add, Complex.exp_add, Complex.exp_log h2, ← h0]
  field_simp

theorem hi_cover_closed (hf : Continuous f) : IsClosed (Cover f) :=
  isClosed_eq (hf.comp continuous_fst) (Complex.continuous_exp.comp continuous_snd)

theorem hi_box_open (η : ℝ) : IsOpen {μ : ℂ | |μ.re| < η ∧ |μ.im| < η} :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem hi_geo [T2Space X] [LocallyCompactSpace X]
    (hr : Continuous fun p : ℂ × X => r p.1 p.2)
    (hf : Continuous f) (hom : ∀ t v, f (r t v) = t * f v)
    (act : ∀ s t v, r s (r t v) = r (s * t) v) (one : ∀ v, r 1 v = v) (hc : c ∈ Cover f)
    (B : Set X) (hB : IsOpen B) (hvB : c.1 ∈ B) (ρ : ℝ) : ∃ C D O Q,
      HIGeo r (Cover f) (LiftLog f c) (hiDom f c) {p | p.1 ∈ B ∧ p.2.re < ρ}
        (comap b (𝓝 (c.1, 0))) C D O Q := by
  have h0 : f c.1 = Complex.exp c.2 := hc
  have hf0 := hi_f0 hc
  -- the parameters
  obtain ⟨η, hη, hη1, B', hB', hvB', hrB⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∃ B' : Set X, IsCompact B' ∧
      c.1 ∈ interior B' ∧ ∀ μ : ℂ, |μ.re| ≤ η → |μ.im| ≤ η → ∀ V ∈ B', r (Complex.exp μ) V ∈ B := by
    have h1 : Continuous fun q : ℂ × X => r (Complex.exp q.1) q.2 :=
      hr.comp ((Complex.continuous_exp.comp continuous_fst).prodMk continuous_snd)
    have h2 : (fun q : ℂ × X => r (Complex.exp q.1) q.2) ⁻¹' B ∈ 𝓝 ((0 : ℂ), c.1) :=
      (hB.preimage h1).mem_nhds (by simpa [one] using hvB)
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 h2
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨B', hB'c, hB'W⟩ := exists_compact_subset isOpen_interior
      (mem_interior_iff_mem_nhds.2 hW)
    refine ⟨min (ε/3) 1, by positivity, min_le_right _ _, B', hB'c, hB'W.1, fun μ h3 h4 V hV => ?_⟩
    refine hUW (mk_mem_prod (hεU ?_) (interior_subset (hB'W.2 hV)))
    rw [mem_ball_zero_iff]
    have h5 := Complex.norm_le_abs_re_add_abs_im μ
    have h6 := min_le_left (ε/3) 1
    linarith
  let σ : ℝ := ρ + c.2.re - 2
  let Rect : ℕ → Set ℂ := fun m => Icc (σ - m) σ ×ℂ Icc (-(m:ℝ)) m
  let Ψ : X × ℂ → X × ℂ := fun q => (r (Complex.exp (q.2 - c.2)) q.1, q.2)
  have hΨ : Continuous Ψ := (hr.comp ((Complex.continuous_exp.comp
    (continuous_snd.sub continuous_const)).prodMk continuous_fst)).prodMk continuous_snd
  let C : ℕ → Set (X × ℂ) := fun m => Ψ '' ((B' ∩ {V | f V = Complex.exp c.2}) ×ˢ Rect m)
  have hC : ∀ m, IsCompact (C m) := fun m =>
    ((hB'.inter_right (isClosed_eq hf continuous_const)).prod
      (isCompact_Icc.reProdIm isCompact_Icc)).image hΨ
  let D : ℕ → X × ℂ → Set (Fin 2 → ℝ) := fun m z => {u | z ∈ C m ∧
    |z.2.re - u 0 - c.2.re| ≤ η ∧ |z.2.im - u 1 - c.2.im| ≤ η}
  have hCmono : ∀ m, C m ⊆ C (m+1) := by
    intro m
    refine image_mono (prod_mono Subset.rfl ?_)
    intro w hw
    rw [Complex.mem_reProdIm] at hw ⊢
    push_cast
    exact ⟨⟨by linarith [hw.1.1], hw.1.2⟩, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  -- the point over `z`
  have hin : ∀ m z, ∀ u ∈ D m z, hiPt r z u ∈ hiDom f c ∧
      (a r (hiPt r z u), LiftLog f c (hiPt r z u)) = z ∧
      (hiPt r z u).1 ∈ B ∧ (hiPt r z u).2.re < ρ := by
    rintro m z u ⟨⟨⟨V, ω⟩, ⟨⟨hV, hfV⟩, hω⟩, rfl⟩, h3, h4⟩
    rw [Complex.mem_reProdIm] at hω
    simp only [Ψ] at h3 h4 ⊢
    set w : ℂ := (u 0 : ℂ) + u 1 * Complex.I with hw
    have hwre : w.re = u 0 := by simp [hw]
    have hwim : w.im = u 1 := by simp [hw]
    let μ : ℂ := ω - w - c.2
    have hμre : |μ.re| ≤ η := by simpa [μ, hwre] using h3
    have hμim : |μ.im| ≤ η := by simpa [μ, hwim] using h4
    have hpt : (hiPt r (r (Complex.exp (ω - c.2)) V, ω) u) = (r (Complex.exp μ) V, w) := by
      unfold hiPt
      refine Prod.ext ?_ rfl
      change r _ (r _ _) = _
      rw [act, ← Complex.exp_add]
      congr 2
      simp only [μ, hw]; ring
    have hdiv : f (r (Complex.exp μ) V) / f c.1 = Complex.exp μ := by
      have hfV' : f V = Complex.exp c.2 := hfV
      rw [hom, hfV', ← h0]; field_simp
    have him1 : |μ.im| ≤ 1 := hμim.trans hη1
    have hpi := Real.pi_gt_three
    have him2 := abs_le.1 him1
    rw [hpt]
    refine ⟨?_, ?_, hrB μ hμre hμim V hV, ?_⟩
    · change f (r (Complex.exp μ) V) / f c.1 ∈ Complex.slitPlane
      rw [hdiv, Complex.mem_slitPlane_iff]
      left
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_le_one him1)
    · refine Prod.ext ?_ ?_
      · change r (Complex.exp w) (r (Complex.exp μ) V) = r (Complex.exp (ω - c.2)) V
        rw [act, ← Complex.exp_add]
        congr 2
        simp only [μ]; ring
      · change c.2 + Complex.log (f (r (Complex.exp μ) V) / f c.1) + w = ω
        rw [hdiv, Complex.log_exp (by linarith) (by linarith)]
        simp only [μ]; ring
    · change w.re < ρ
      have h5 := (abs_le.1 (hμre.trans hη1)).1
      have h6 : μ.re = ω.re - w.re - c.2.re := by simp [μ]
      have h7 : ω.re ≤ ρ + c.2.re - 2 := hω.1.2
      linarith
  let O : ℕ → Set (X × ℂ) := fun m => {z | r (Complex.exp (c.2 - z.2)) z.1 ∈ interior B'} ∩
    {z | z.2.re ∈ Ioo (σ - m) σ ∧ z.2.im ∈ Ioo (-(m:ℝ)) m}
  have hO : ∀ m, IsOpen (O m) := by
    intro m
    refine (isOpen_interior.preimage (hr.comp ((Complex.continuous_exp.comp
      (continuous_const.sub continuous_snd)).prodMk continuous_fst))).inter ?_
    exact (isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_snd)).inter
      (isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_snd))
  have hOC : ∀ m, O m ∩ Cover f ⊆ C m := by
    rintro m ⟨y, ω⟩ ⟨⟨h1, h2, h3⟩, h4⟩
    have h4' : f y = Complex.exp ω := h4
    refine ⟨(r (Complex.exp (c.2 - ω)) y, ω), ⟨⟨interior_subset h1, ?_⟩, ?_⟩, ?_⟩
    · change f (r _ y) = _
      rw [hom, h4', ← Complex.exp_add]; congr 1; ring
    · exact Complex.mem_reProdIm.2 ⟨Ioo_subset_Icc_self h2, Ioo_subset_Icc_self h3⟩
    · refine Prod.ext ?_ rfl
      change r _ (r _ y) = y
      rw [act, ← Complex.exp_add]
      have : ω - c.2 + (c.2 - ω) = 0 := by ring
      rw [this, Complex.exp_zero, one]
  let Q : ℕ → Set (X × ℂ) := fun m => hiDom f c ∩
    (fun p => ((a r p, LiftLog f c p), Complex.log (f p.1 / f c.1))) ⁻¹'
      (O m ×ˢ {μ : ℂ | |μ.re| < η ∧ |μ.im| < η})
  refine ⟨C, D, O, Q, hC, hCmono, fun m z u hu => ⟨hCmono m hu.1, hu.2⟩, ?_, ?_, ?_,
    fun m z u hu => ⟨(hin m z u hu).1, (hin m z u hu).2.1⟩,
    fun m z _ u hu => (hin m z u hu).2.2, hO, hOC, ?_, ?_, ?_⟩
  · intro m z hz
    refine ⟨![z.2.re - c.2.re - η, z.2.im - c.2.im - η], ![z.2.re - c.2.re + η, z.2.im - c.2.im + η],
      ?_, ?_⟩
    · intro j; fin_cases j <;> simp <;> linarith
    · ext u
      simp only [D, mem_ofPred_eq, hz, true_and, abs_le, mem_Icc, Pi.le_def, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · intro m
    have h1 : IsClosed {q : (X × ℂ) × (Fin 2 → ℝ) | q.1 ∈ C m} :=
      (hC m).isClosed.preimage continuous_fst
    have h2 : IsClosed {q : (X × ℂ) × (Fin 2 → ℝ) | |q.1.2.re - q.2 0 - c.2.re| ≤ η} :=
      isClosed_le (by fun_prop) continuous_const
    have h3 : IsClosed {q : (X × ℂ) × (Fin 2 → ℝ) | |q.1.2.im - q.2 1 - c.2.im| ≤ η} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter (h2.inter h3)
  · intro m
    let g : (X × ℂ) × (ℝ × ℝ) → Fin 2 → ℝ := fun q =>
      ![q.1.2.re - c.2.re - q.2.1, q.1.2.im - c.2.im - q.2.2]
    have hg : Continuous g := by
      refine continuous_pi fun j => ?_
      fin_cases j
      · change Continuous fun q : (X × ℂ) × (ℝ × ℝ) => q.1.2.re - c.2.re - q.2.1
        fun_prop
      · change Continuous fun q : (X × ℂ) × (ℝ × ℝ) => q.1.2.im - c.2.im - q.2.2
        fun_prop
    refine ⟨g '' (C m ×ˢ (Icc (-η) η ×ˢ Icc (-η) η)),
      ((hC m).prod (isCompact_Icc.prod isCompact_Icc)).image hg, fun z u hu => ?_⟩
    refine ⟨(z, (z.2.re - u 0 - c.2.re, z.2.im - u 1 - c.2.im)),
      ⟨hu.1, abs_le.1 hu.2.1, abs_le.1 hu.2.2⟩, ?_⟩
    funext j
    fin_cases j
    · change z.2.re - c.2.re - (z.2.re - u 0 - c.2.re) = u 0
      ring
    · change z.2.im - c.2.im - (z.2.im - u 1 - c.2.im) = u 1
      ring
  · intro m
    exact ContinuousOn.isOpen_inter_preimage ((hi_lift_cont hr hf).prodMk (hi_log_cont hf))
      (hi_dom_open hf) ((hO m).prod (hi_box_open η))
  · rintro m p ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, hOC m ⟨h2, hi_lift_maps hom hc p h1⟩, ?_, ?_⟩
    · have : (LiftLog f c p).re - p.2.re - c.2.re = (Complex.log (f p.1 / f c.1)).re := by
        simp only [LiftLog, Complex.add_re]; ring
      change |(LiftLog f c p).re - p.2.re - c.2.re| ≤ η
      rw [this]; exact h3.le
    · have : (LiftLog f c p).im - p.2.im - c.2.im = (Complex.log (f p.1 / f c.1)).im := by
        simp only [LiftLog, Complex.add_im]; ring
      change |(LiftLog f c p).im - p.2.im - c.2.im| ≤ η
      rw [this]; exact h4.le
  · have h1 : ContinuousAt (fun v : X => f v / f c.1) c.1 := (hf.div_const _).continuousAt
    have h2 : f c.1 / f c.1 = 1 := div_self hf0
    have h3 : ∀ᶠ v in 𝓝 c.1, f v / f c.1 ∈ Complex.slitPlane :=
      h1.eventually (by
        change ∀ᶠ y in 𝓝 (f c.1 / f c.1), y ∈ Complex.slitPlane
        rw [h2]; exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
    have h4 : ContinuousAt (fun v : X => Complex.log (f v / f c.1)) c.1 :=
      h1.clog (by rw [h2]; exact Complex.one_mem_slitPlane)
    have h5 : Complex.log (f c.1 / f c.1) = 0 := by rw [h2, Complex.log_one]
    have h6 : ∀ᶠ v in 𝓝 c.1, |(Complex.log (f v / f c.1)).re| < η ∧
        |(Complex.log (f v / f c.1)).im| < η :=
      h4.eventually (by
        change ∀ᶠ μ in 𝓝 (Complex.log (f c.1 / f c.1)), μ ∈ {μ : ℂ | |μ.re| < η ∧ |μ.im| < η}
        rw [h5]; exact (hi_box_open η).mem_nhds (by simp [hη]))
    have h8 : ∀ᶠ v in 𝓝 c.1, r (Complex.exp (-Complex.log (f v / f c.1))) v ∈ interior B' := by
      have h9 : ContinuousAt (fun v : X => r (Complex.exp (-Complex.log (f v / f c.1))) v) c.1 :=
        ContinuousAt.comp (g := fun p : ℂ × X => r p.1 p.2) hr.continuousAt
          ((h4.neg.cexp).prodMk continuousAt_id)
      exact h9.eventually (by
        change ∀ᶠ y in 𝓝 (r (Complex.exp (-Complex.log (f c.1 / f c.1))) c.1), y ∈ interior B'
        rw [h5, neg_zero, Complex.exp_zero, one]
        exact isOpen_interior.mem_nhds hvB')
    filter_upwards [hi_end (h3.and (h6.and h8)) (ρ - 3)] with p hp
    obtain ⟨⟨h9, h10, h11⟩, h12⟩ := hp
    obtain ⟨m, hm⟩ := exists_nat_gt (max (σ - (LiftLog f c p).re) |(LiftLog f c p).im|)
    have hm1 := (le_max_left _ _).trans_lt hm
    have hm2 := abs_lt.1 ((le_max_right _ _).trans_lt hm)
    refine ⟨m, h9, ⟨?_, ⟨?_, ?_⟩, hm2⟩, h10⟩
    · change r (Complex.exp (c.2 - LiftLog f c p)) (r (Complex.exp p.2) p.1) ∈ interior B'
      rw [act, ← Complex.exp_add]
      have : c.2 - LiftLog f c p + p.2 = -Complex.log (f p.1 / f c.1) := by
        simp only [LiftLog]; ring
      rw [this]; exact h11
    · change σ - m < (LiftLog f c p).re
      linarith
    · change (LiftLog f c p).re < σ
      have h13 : (LiftLog f c p).re = c.2.re + (Complex.log (f p.1 / f c.1)).re + p.2.re := by
        simp only [LiftLog, Complex.add_re]
      have h14 := (abs_lt.1 h10.1).2
      simp only [σ]
      linarith

end

end HIStalk
section HIFinal

/-- Stalks of `K` on the cover are computed by germs of `I` at the end of the orbit: surjectivity. -/
theorem stalk_surj {k : Type} [Field k] {n : ℕ} {r : ℂ → Space n → Space n}
    {I K : SheafComplex k (Space n)} {J : SheafComplex k (Space n × ℂ)}
    (M : Specialization r I J K) {f : Space n → ℂ}
    (hr : Continuous fun p : ℂ × Space n => r p.1 p.2)
    (hf : Continuous f) (hom : ∀ t v, f (r t v) = t * f v) (hI : FlabbyAlong I Prod.fst (Cover f))
    (act : ∀ s t v, r s (r t v) = r (s * t) v) (one : ∀ v, r 1 v = v)
    {c : Space n × ℂ} (hc : c ∈ Cover f) (i : ℤ) (κ : K.V (i+1) c.1) (hκ : K.d (i+1) c.1 κ = 0) :
    ∃ s, On I Prod.fst (Cover f) (i+1) s ∧
      (∀ᶠ p in comap b (𝓝 (c.1, 0)), I.d (i+1) _ (s (a r p, LiftLog f c p)) = 0) ∧
      ∃ τ : K.V i c.1, κ - Transfer M (LiftLog f) (i+1) s c = K.d i c.1 τ := by
  obtain ⟨t, ht1', ht2', τ0, hτ0'⟩ : ∃ t : ∀ p, J.V (i+1) p,
      (∀ᶠ p in comap b (𝓝 (c.1, 0)), t ∈ J.localSections (i+1) p) ∧
      (∀ᶠ p in comap b (𝓝 (c.1, 0)), J.d (i+1) p (t p) = 0) ∧
      ∃ τ0 : K.V i c.1, K.d i c.1 τ0 = κ - M.sp (i+1) c.1 t := by
    obtain ⟨t, ⟨ht1, ht2⟩, τ0, -, hτ0⟩ := ((M.quasi c.1).2 i).2 (fun _ => κ)
      ⟨trivial, Filter.eventually_top.2 fun _ => hκ⟩
    exact ⟨t, ht1, ht2, τ0 (), Filter.eventually_top.1 hτ0 ()⟩
  obtain ⟨σ, hσ, τ, hτ1, hτ2, hτ3⟩ := hi_solve M.pull hr act one hI (hi_cover_closed hf)
    (hi_dom_open (c := c) hf) (hi_lift_cont hr hf) (hi_lift_maps hom hc) (v := c.1)
    (hi_geo hr hf hom act one hc) i 0 (hiOn I Prod.fst (Cover f) (i+1+1)).zero_mem t ht1'
    (Eventually.of_forall fun p => map_zero _) (by
      filter_upwards [ht2'] with p hp
      rw [hp, add_zero]
      exact map_zero _)
  refine ⟨σ, hσ, ?_, τ0 + M.sp i c.1 τ, ?_⟩
  · filter_upwards [hτ2] with p hp
    simpa using hp
  · let mσ : ∀ p, J.V (i+1) p := fun p => M.pull.map (i+1) p (σ (a r p, LiftLog f c p))
    let dτ : ∀ p, J.V (i+1) p := fun p => J.d i p (τ p)
    have h1 : K.d i c.1 (M.sp i c.1 τ) = M.sp (i+1) c.1 dτ :=
      Filter.eventually_top.1 ((M.quasi c.1).1 i τ hτ1).2.2 ()
    have h2 : ∀ᶠ p in comap b (𝓝 (c.1, 0)), (t - mσ - dτ) p = 0 := by
      filter_upwards [hτ3] with p hp
      change t p - mσ p - dτ p = 0
      rw [sub_sub]
      exact sub_eq_zero.2 hp
    have h3 : M.sp (i+1) c.1 (t - mσ - dτ) = 0 := by
      have h4 : (Push J b (c.1, 0)).valid (i+1) (t - mσ - dτ) := by
        filter_upwards [hi_end_open h2] with p hp
        exact J.localAt (i+1) p 0 _ (hp.mono fun q hq => hq.symm)
          (J.localSections (i+1) p).zero_mem
      exact Filter.eventually_top.1 (((M.quasi c.1).1 (i+1) _ h4).2.1 h2) ()
    have h5 : Transfer M (LiftLog f) (i+1) σ c = M.sp (i+1) c.1 mσ := rfl
    rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h3
    rw [h5, map_add, hτ0', h1, h3]
    abel

/-- Stalks of `K` on the cover are computed by germs of `I` at the end of the orbit: injectivity. -/
theorem stalk_inj {k : Type} [Field k] {n : ℕ} {r : ℂ → Space n → Space n}
    {I K : SheafComplex k (Space n)} {J : SheafComplex k (Space n × ℂ)}
    (M : Specialization r I J K) {f : Space n → ℂ}
    (hr : Continuous fun p : ℂ × Space n => r p.1 p.2)
    (hf : Continuous f) (hom : ∀ t v, f (r t v) = t * f v) (hI : FlabbyAlong I Prod.fst (Cover f))
    (act : ∀ s t v, r s (r t v) = r (s * t) v) (one : ∀ v, r 1 v = v)
    {c : Space n × ℂ} (hc : c ∈ Cover f) (i : ℤ) (s : ∀ c : Space n × ℂ, I.V (i+1) c.1)
    (hs : On I Prod.fst (Cover f) (i+1) s)
    (hcl : ∀ᶠ p in comap b (𝓝 (c.1, 0)), I.d (i+1) _ (s (a r p, LiftLog f c p)) = 0)
    (τ : K.V i c.1) (hτ : Transfer M (LiftLog f) (i+1) s c = K.d i c.1 τ) :
    ∃ σ, On I Prod.fst (Cover f) i σ ∧
      ∀ᶠ p in comap b (𝓝 (c.1, 0)),
        s (a r p, LiftLog f c p) = I.d i _ (σ (a r p, LiftLog f c p)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
  let m : ∀ p, J.V (j+1+1) p := fun p => M.pull.map (j+1+1) p (s (a r p, LiftLog f c p))
  have hm : On J id (hiDom f c) (j+1+1) m :=
    (hiPhi M.pull (hi_lift_cont hr hf) (hi_lift_maps hom hc) (j+1+1) ⟨s, hs⟩).2
  have hdom : ∀ᶠ p in comap b (𝓝 (c.1, 0)), p ∈ hiDom f c := by
    obtain ⟨C, D, O, Q, G⟩ := hi_geo hr hf hom act one hc univ isOpen_univ (mem_univ _) 0
    filter_upwards [G.cover] with p hp
    obtain ⟨m, hm⟩ := hp
    exact (G.QD m p hm).1
  obtain ⟨t, ht', hdt'⟩ : ∃ t : ∀ p, J.V (j+1) p,
      (∀ᶠ p in comap b (𝓝 (c.1, 0)), t ∈ J.localSections (j+1) p) ∧
      ∀ᶠ p in comap b (𝓝 (c.1, 0)), J.d (j+1) p (t p) = m p := by
    obtain ⟨t, ht, hdt⟩ := ((M.quasi c.1).2 (j+1)).1 m
      ⟨by
        filter_upwards [hdom] with p hp
        exact hi_sec (hi_dom_open hf) hm hp, by
        filter_upwards [hcl] with p hp
        change J.d (j+1+1) p (M.pull.map (j+1+1) p _) = 0
        rw [hi_chain, hp, map_zero]⟩
      ⟨fun _ => τ, trivial, Filter.eventually_top.2 fun _ => hτ.symm⟩
    exact ⟨t, ht, hdt⟩
  obtain ⟨σ, hσ, -, -, h2, -⟩ := hi_solve M.pull hr act one hI (hi_cover_closed hf)
    (hi_dom_open (c := c) hf) (hi_lift_cont hr hf) (hi_lift_maps hom hc) (v := c.1)
    (hi_geo hr hf hom act one hc) j s hs (-t) (by
      filter_upwards [ht'] with p hp
      exact (J.localSections _ p).neg_mem hp) hcl (by
      filter_upwards [hdt'] with p hp
      change m p + J.d (j+1) p (-(t p)) = 0
      rw [map_neg, hp, add_neg_cancel])
  refine ⟨-σ, (hiOn I Prod.fst (Cover f) (j+1)).neg_mem hσ, ?_⟩
  filter_upwards [h2] with p hp
  change _ = I.d (j+1) _ (-(σ _))
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left hp

end HIFinal

theorem sl_continuous_b : Continuous (b : X × ℂ → X × ℂ) :=
  continuous_fst.prodMk (Complex.continuous_exp.comp continuous_snd)

/-- Neighbourhoods of a fibre contain open ones. -/
theorem sl_eventually_comap_nhds {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {g : Y → Z}
    (hg : Continuous g) {z : Z} {P : Y → Prop} (h : ∀ᶠ y in comap g (𝓝 z), P y) :
    ∀ᶠ y in comap g (𝓝 z), ∀ᶠ y' in 𝓝 y, P y' := by
  rw [eventually_comap] at h ⊢
  filter_upwards [eventually_eventually_nhds.2 h] with z' hz' y hy
  subst hy
  exact (hg.continuousAt.eventually hz').mono fun y' hy' => hy' y' rfl

/-- `sp` only depends on germs along the fibre, for arbitrary families. -/
theorem sl_sp_zero (M : Specialization r I J K) {i : ℤ} {x : X} {s : ∀ p, J.V i p}
    (h : ∀ᶠ p in comap b (𝓝 (x, (0:ℂ))), s p = 0) : M.sp i x s = 0 := by
  have hv : (Push J b (x, 0)).valid i s :=
    (sl_eventually_comap_nhds sl_continuous_b h).mono fun p hp =>
      J.localAt i p 0 s (hp.mono fun y hy => hy.symm) (J.localSections i p).zero_mem
  exact eventually_top.1 (((M.quasi x).1 i s hv).2.1 h) ()

theorem sl_sp_congr (M : Specialization r I J K) {i : ℤ} {x : X} {s t : ∀ p, J.V i p}
    (h : ∀ᶠ p in comap b (𝓝 (x, (0:ℂ))), s p = t p) : M.sp i x s = M.sp i x t := by
  rw [← sub_eq_zero, ← map_sub]
  exact sl_sp_zero M (h.mono fun p hp => sub_eq_zero.2 hp)

theorem sl_sp_d (M : Specialization r I J K) {i : ℤ} {x : X} {s : ∀ p, J.V i p}
    (hs : (Push J b (x, 0)).valid i s) :
    K.d i x (M.sp i x s) = M.sp (i+1) x (fun p => J.d i p (s p)) :=
  eventually_top.1 ((M.quasi x).1 i s hs).2.2 ()

theorem sl_pull_d (M : Specialization r I J K) (i : ℤ) (p : X × ℂ) (u : I.V i (a r p)) :
    J.d i p (M.pull.map i p u) = M.pull.map (i+1) p (I.d i (a r p) u) :=
  eventually_top.1 ((M.pull.quasi p).1 i (fun _ => u) trivial).2.2 ()

/-- Pulling a section back along `p ↦ (a r p, z p)` gives a germ of a section of `J`. -/
theorem sl_valid_pull (M : Specialization r I J K) (har : Continuous (a r)) {i : ℤ}
    {A : Set (X × ℂ)} {s : ∀ q : X × ℂ, I.V i q.1} (hs : On I Prod.fst A i s) {x : X}
    {z : X × ℂ → ℂ}
    (h : ∀ᶠ p in comap b (𝓝 (x, (0:ℂ))), (a r p, z p) ∈ A ∧ ContinuousAt z p) :
    (Push J b (x, 0)).valid i (fun p => M.pull.map i p (s (a r p, z p))) := by
  refine (sl_eventually_comap_nhds sl_continuous_b h).mono fun p hp => ?_
  have hp0 := hp.self_of_nhds
  obtain ⟨t, ht, hst⟩ := hs (a r p, z p) hp0.1
  have htend : Tendsto (fun p' => (a r p', z p')) (𝓝 p) (𝓝[A] (a r p, z p)) :=
    tendsto_nhdsWithin_iff.2 ⟨har.continuousAt.prodMk hp0.2, hp.mono fun y hy => hy.1⟩
  refine J.localAt i p _ _ ?_ (M.pull.sections i p t ht)
  exact (htend.eventually hst).mono fun p' hp' => congrArg (M.pull.map i p') hp'.symm

theorem sl_continuous_a (hr : Continuous fun q : ℂ × X => r q.1 q.2) : Continuous (a r) :=
  hr.comp ((Complex.continuous_exp.comp continuous_snd).prodMk continuous_fst)

/-- Sections of `I` over the open set `Y`, as a complex over the base `B` through `q`. -/
def sl_ofSheaf {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    (I : SheafComplex k X) (Y : Set X) (q : X → B) : Sys B where
  G i := {s : ∀ y, I.V i y // s ∈ ⨅ y ∈ Y, I.localSections i y}
  grp i := inferInstanceAs (AddCommGroup ↥(⨅ y ∈ Y, I.localSections i y))
  d i := {
    toFun := fun s => ⟨fun y => I.d i y (s.1 y), by
      have h := s.2
      simp only [Submodule.mem_iInf] at h ⊢
      exact fun y hy => I.differential i y _ (h y hy)⟩
    map_zero' := by ext y; exact map_zero _
    map_add' := by intro s t; ext y; exact map_add _ _ _ }
  dd i s := by ext y; exact I.dd i y _
  bdd := by
    obtain ⟨b, hb⟩ := I.boundedBelow
    exact ⟨b, fun i hi s => by
      ext y
      have := hb i hi y
      exact Subsingleton.elim _ _⟩
  N i z := {
    carrier := {s | ∃ U ∈ 𝓝 z, ∀ y ∈ Y, q y ∈ U → s.1 y = 0}
    zero_mem' := ⟨univ, univ_mem, fun _ _ _ => rfl⟩
    add_mem' := by
      rintro s t ⟨U, hU, h1⟩ ⟨V, hV, h2⟩
      refine ⟨U ∩ V, inter_mem hU hV, fun y hy hq => ?_⟩
      have h3 := h1 y hy hq.1
      have h4 := h2 y hy hq.2
      change s.1 y + t.1 y = 0
      rw [h3, h4, add_zero]
    neg_mem' := by
      rintro s ⟨U, hU, h1⟩
      refine ⟨U, hU, fun y hy hq => ?_⟩
      change -s.1 y = 0
      rw [h1 y hy hq, neg_zero] }
  open_N i s := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨U, hU, h⟩
    filter_upwards [eventually_mem_nhds_iff.2 hU] with z' hz'
    exact ⟨U, hz', h⟩
  d_N := by
    rintro i z s ⟨U, hU, h⟩
    refine ⟨U, hU, fun y hy hq => ?_⟩
    change I.d i y (s.1 y) = 0
    rw [h y hy hq, map_zero]

/-- `s` is a section of `E^i` near every point of `U`. -/
def sl_Sec {k Y : Type} [Field k] [TopologicalSpace Y] (E : SheafComplex k Y) (U : Set Y) (i : ℤ)
    (s : ∀ y, E.V i y) : Prop :=
  ∀ y ∈ U, s ∈ E.localSections i y

theorem sl_Sec_extend {k Y : Type} [Field k] [TopologicalSpace Y] {E : SheafComplex k Y}
    (hE : FlabbyAlong E id univ) {U : Set Y} (hU : IsOpen U) {i : ℤ}
    {s : ∀ y, E.V i y} (hs : sl_Sec E U i s) :
    ∃ t : ∀ y, E.V i y, (∀ y, t ∈ E.localSections i y) ∧ ∀ y ∈ U, t y = s y := by
  obtain ⟨t, ht, h⟩ := hE i U hU s
    (fun y hy => ⟨s, hs y hy.2, Eventually.of_forall fun _ => rfl⟩)
  refine ⟨t, fun y => ?_, fun y hy => h y ⟨mem_univ _, hy⟩⟩
  obtain ⟨t', ht', h'⟩ := ht y (mem_univ _)
  rw [nhdsWithin_univ] at h'
  exact E.localAt i y t' t (h'.mono fun z hz => hz.symm) ht'

theorem sl_ext {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    {I : SheafComplex k X} (hI : FlabbyAlong I id univ) (Y : Set X) (q : X → B) {U : Set X}
    (hU : IsOpen U) {i : ℤ} {s : ∀ y, I.V i y} (hs : sl_Sec I U i s) :
    ∃ t : (sl_ofSheaf I Y q).G i, ∀ y ∈ U, t.1 y = s y := by
  obtain ⟨t, ht, h⟩ := sl_Sec_extend hI hU hs
  exact ⟨⟨t, by simp only [Submodule.mem_iInf]; exact fun y _ => ht y⟩, h⟩

theorem sl_mem {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    {I : SheafComplex k X} {Y : Set X} {q : X → B} {i : ℤ} (s : (sl_ofSheaf I Y q).G i) :
    ∀ y ∈ Y, s.1 ∈ I.localSections i y := by
  have h := s.2
  simp only [Submodule.mem_iInf] at h
  exact h

theorem sl_ofSheaf_flab {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    {I : SheafComplex k X} (hI : FlabbyAlong I id univ) {Y : Set X} (hY : IsOpen Y) {q : X → B}
    (hq : ContinuousOn q Y) : (sl_ofSheaf I Y q).Flab := by
  classical
  intro i ι W s hW hs
  have hop : ∀ a, IsOpen (Y ∩ q ⁻¹' W a) := fun a => hq.isOpen_inter_preimage hY (hW a)
  let t : ∀ y, I.V i y := fun y =>
    if h : ∃ a, y ∈ Y ∩ q ⁻¹' W a then (s h.choose).1 y else 0
  have ht : ∀ a, ∀ y ∈ Y ∩ q ⁻¹' W a, t y = (s a).1 y := by
    intro a y hy
    have h : ∃ a, y ∈ Y ∩ q ⁻¹' W a := ⟨a, hy⟩
    have h1 : t y = (s h.choose).1 y := dif_pos h
    rw [h1]
    obtain ⟨U, hU, h2⟩ := hs h.choose a (q y) ⟨h.choose_spec.2, hy.2⟩
    have h3 := h2 y hy.1 (mem_of_mem_nhds hU)
    exact sub_eq_zero.1 h3
  have hsec : sl_Sec I (⋃ a, Y ∩ q ⁻¹' W a) i t := by
    intro y hy
    obtain ⟨a, ha⟩ := mem_iUnion.1 hy
    exact I.localAt i y _ _ (eventually_of_mem ((hop a).mem_nhds ha)
      fun z hz => (ht a z hz).symm) (sl_mem (s a) y ha.1)
  obtain ⟨r, hr⟩ := sl_ext hI Y q (isOpen_iUnion hop) hsec
  refine ⟨r, fun a z hz => ⟨W a, (hW a).mem_nhds hz, fun y hy hqy => ?_⟩⟩
  have h1 := hr y (mem_iUnion.2 ⟨a, hy, hqy⟩)
  change r.1 y - (s a).1 y = 0
  rw [h1, ht a y ⟨hy, hqy⟩, sub_self]

/-- The resolution at one point: chain identity, injectivity and surjectivity on cohomology. -/
theorem sl_res {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
    {F : SheafComplex k X} {p : Y → X} {I : SheafComplex k Y} (R : Resolution F p I) (v : Y) :
    (∀ i x, I.d i v (R.map i v x) = R.map (i+1) v (F.d i (p v) x)) ∧
    (∀ i x, F.d (i+1) (p v) x = 0 → ∀ t, I.d i v t = R.map (i+1) v x →
      ∃ w, F.d i (p v) w = x) ∧
    (∀ i y, I.d (i+1) v y = 0 → ∃ x, F.d (i+1) (p v) x = 0 ∧
      ∃ t, I.d i v t = y - R.map (i+1) v x) := by
  obtain ⟨hc, hq⟩ := R.quasi v
  refine ⟨fun i x => ?_, fun i x hx t ht => ?_, fun i y hy => ?_⟩
  · exact eventually_top.1 (hc i (fun _ => x) trivial).2.2 ()
  · obtain ⟨w, -, hw⟩ := (hq i).1 (fun _ => x) ⟨trivial, eventually_top.2 fun _ => hx⟩
      ⟨fun _ => t, trivial, eventually_top.2 fun _ => ht⟩
    exact ⟨w (), eventually_top.1 hw ()⟩
  · obtain ⟨s, ⟨-, hs⟩, w, -, hw⟩ := (hq i).2 (fun _ => y)
      ⟨trivial, eventually_top.2 fun _ => hy⟩
    exact ⟨s (), eventually_top.1 hs (), w (), eventually_top.1 hw ()⟩

theorem sl_N_iff {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    {I : SheafComplex k X} {Y : Set X} (hY : IsOpen Y) {q : X → B} (hinj : InjOn q Y)
    (hopn : ∀ v ∈ Y, 𝓝 (q v) ≤ map q (𝓝 v)) {i : ℤ} (s : (sl_ofSheaf I Y q).G i) {v : X}
    (hv : v ∈ Y) : s ∈ (sl_ofSheaf I Y q).N i (q v) ↔ s.1 v = 0 := by
  constructor
  · rintro ⟨U, hU, h⟩
    exact h v hv (mem_of_mem_nhds hU)
  · intro h
    have h1 := I.uniqueGerm i v s.1 (sl_mem s v hv) h
    refine ⟨q '' ({y | s.1 y = 0} ∩ Y),
      hopn v hv (image_mem_map (inter_mem h1 (hY.mem_nhds hv))), ?_⟩
    rintro y hy ⟨y', ⟨h2, h3⟩, h4⟩
    rw [← hinj h3 hy h4]
    exact h2

theorem sl_real {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    {I : SheafComplex k X} (hI : FlabbyAlong I id univ) (Y : Set X) (q : X → B) {i : ℤ} (v : X)
    (w : I.V i v) : ∃ t : (sl_ofSheaf I Y q).G i, t.1 v = w := by
  obtain ⟨s, hs, h⟩ := I.realize i v w
  obtain ⟨U, hU, hUo, hvU⟩ := eventually_nhds_iff.1 (I.nearby i v s hs)
  obtain ⟨t, ht⟩ := sl_ext hI Y q hUo (s := s) hU
  exact ⟨t, (ht v hvU).trans h⟩

theorem sl_Bd_iff {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    {I : SheafComplex k X} (hI : FlabbyAlong I id univ) {Y : Set X} (hY : IsOpen Y) {q : X → B}
    (hinj : InjOn q Y) (hopn : ∀ v ∈ Y, 𝓝 (q v) ≤ map q (𝓝 v)) {i : ℤ}
    (s : (sl_ofSheaf I Y q).G (i+1)) {v : X} (hv : v ∈ Y) :
    (sl_ofSheaf I Y q).Bd (q v) s ↔ ∃ w, s.1 v = I.d i v w := by
  constructor
  · rintro ⟨σ, hσ⟩
    have h := (sl_N_iff hY hinj hopn _ hv).1 hσ
    exact ⟨σ.1 v, sub_eq_zero.1 h⟩
  · rintro ⟨w, hw⟩
    obtain ⟨σ, hσ⟩ := sl_real hI Y q v w
    refine ⟨σ, (sl_N_iff hY hinj hopn _ hv).2 ?_⟩
    change s.1 v - I.d i v (σ.1 v) = 0
    rw [hσ, hw, sub_self]

theorem sl_mul {e u δ : ℝ} (he : 0 < e) : e * u < δ * e ↔ u < δ :=
  ⟨fun h => lt_of_mul_lt_mul_left (by linarith) he.le,
    fun h => by have := mul_lt_mul_of_pos_left h he; linarith⟩

/-- Both actions: continuity, action laws, `x` is fixed, and balls around `x` in terms of the
end point of the orbit. -/
theorem sl_form {n : ℕ} {r : ℂ → Space n → Space n}
    (hform : (∀ t v, r t v = t • v) ∨ ∃ j, ∀ t v, r t v = scaleNormal j t v)
    {x : Space n} (hx : r 0 x = x) :
    (Continuous fun p : ℂ × Space n => r p.1 p.2) ∧ (∀ s t v, r s (r t v) = r (s * t) v) ∧
    (∀ v, r 1 v = v) ∧ (∀ t, r t x = x) ∧
    ∃ g φ : Space n → ℝ, Continuous g ∧ Continuous φ ∧ ∀ δ > 0, ∀ v u,
      (‖v - x‖ < δ ↔ g (r (Complex.exp u) v) < δ ∧
        φ (r (Complex.exp u) v) < δ * Real.exp u.re) := by
  rcases hform with h | ⟨j, h⟩
  · have hx0 : x = 0 := by rw [← hx, h, zero_smul]
    subst hx0
    refine ⟨?_, ?_, ?_, ?_, fun _ => 0, fun y => ‖y‖, continuous_const, continuous_norm, ?_⟩
    · simp only [h]; exact continuous_fst.smul continuous_snd
    · intro s t v; simp only [h, smul_smul]
    · intro v; rw [h, one_smul]
    · intro t; rw [h, smul_zero]
    · intro δ hδ v u
      change ‖v - 0‖ < δ ↔ 0 < δ ∧ ‖r (Complex.exp u) v‖ < δ * Real.exp u.re
      rw [h, sub_zero, norm_smul, Complex.norm_exp, sl_mul (Real.exp_pos _)]
      exact ⟨fun h => ⟨hδ, h⟩, fun h => h.2⟩
  · have hxj : x j = 0 := by
      have h1 := congrFun hx j
      rw [h, scaleNormal, Function.update_self, zero_mul] at h1
      exact h1.symm
    refine ⟨?_, ?_, ?_, ?_, fun y => ‖Function.update (y - x) j 0‖, fun y => ‖y j‖, ?_, ?_, ?_⟩
    · simp only [h, scaleNormal]
      exact continuous_snd.update j (continuous_fst.mul ((continuous_apply j).comp continuous_snd))
    · intro s t v
      simp only [h, scaleNormal, Function.update_self, Function.update_idem, mul_assoc]
    · intro v; simp only [h, scaleNormal, one_mul, Function.update_eq_self]
    · intro t
      have h1 : Function.update x j (x j) = x := Function.update_eq_self _ _
      rw [h, scaleNormal, hxj, mul_zero]
      rwa [hxj] at h1
    · exact ((continuous_id.sub continuous_const).update j continuous_const).norm
    · exact (continuous_apply j).norm
    · intro δ hδ v u
      change ‖v - x‖ < δ ↔ ‖Function.update (r (Complex.exp u) v - x) j 0‖ < δ ∧
        ‖r (Complex.exp u) v j‖ < δ * Real.exp u.re
      have h1 : Function.update (r (Complex.exp u) v - x) j 0 = Function.update (v - x) j 0 := by
        rw [h, scaleNormal]; ext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi]
      have h2 : ‖r (Complex.exp u) v j‖ = Real.exp u.re * ‖v j‖ := by
        rw [h, scaleNormal, Function.update_self, norm_mul, Complex.norm_exp]
      rw [h1, h2, sl_mul (Real.exp_pos _), pi_norm_lt_iff hδ, pi_norm_lt_iff hδ]
      constructor
      · intro h3
        refine ⟨fun i => ?_, by simpa [hxj] using h3 j⟩
        by_cases hi : i = j
        · subst hi; simpa using hδ
        · simpa [hi] using h3 i
      · rintro ⟨h3, h4⟩ i
        by_cases hi : i = j
        · subst hi; simpa [hxj] using h4
        · simpa [hi] using h3 i

/-- A basis of the end `(x, -∞)`. -/
theorem sl_tube {n : ℕ} {x : Space n} {P : Space n × ℂ → Prop} :
    (∀ᶠ p in comap b (𝓝 (x, (0:ℂ))), P p) ↔
      ∃ ε > 0, ∀ p : Space n × ℂ, ‖p.1 - x‖ < ε ∧ p.2.re < Real.log ε → P p := by
  have hb : ∀ ε > 0, ∀ p : Space n × ℂ, b p ∈ Metric.ball (x, (0:ℂ)) ε ↔
      ‖p.1 - x‖ < ε ∧ p.2.re < Real.log ε := by
    intro ε hε p
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right,
      Real.lt_log_iff_exp_lt hε, ← Complex.norm_exp]
    rfl
  constructor
  · intro h
    obtain ⟨V, hV, hVP⟩ := h
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 hV
    exact ⟨ε, hε, fun p hp => hVP (h1 ((hb ε hε p).2 hp))⟩
  · rintro ⟨ε, hε, h⟩
    exact ⟨Metric.ball (x, (0:ℂ)) ε, Metric.ball_mem_nhds _ hε, fun p hp => h p ((hb ε hε p).1 hp)⟩

/-- Exhaustion of the region by compact sets with box fibres. -/
theorem sl_exhaust {n : ℕ} {g φ : Space n → ℝ} (hg : Continuous g) (hφ : Continuous φ) {δ : ℝ}
    (hδ : 0 < δ) (L : ℝ) :
    ∃ Z : ℕ → Set (Space n × (Fin 2 → ℝ)), (∀ m, IsCompact (Z m)) ∧
      (∀ m, Z m ⊆ interior (Z (m+1))) ∧
      ⋃ m, Z m = {p | g p.1 < δ ∧ φ p.1 < δ * Real.exp (p.2 0) ∧ p.2 0 < L} ∧
      ∀ m y, ∃ α β : Fin 2 → ℝ, {u | (y, u) ∈ Z m} = Icc α β := by
  let ε : ℕ → ℝ := fun m => δ / (m + 2)
  have hε : ∀ m, 0 < ε m := fun m => by positivity
  have hεδ : ∀ m, ε m < δ := fun m => by
    change δ / ((m:ℝ) + 2) < δ
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hεs : ∀ m, ε (m+1) < ε m := fun m => by
    change δ / (((m+1 : ℕ):ℝ) + 2) < δ / ((m:ℝ) + 2)
    apply div_lt_div_of_pos_left hδ (by positivity)
    push_cast; linarith
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 2)
    refine this.congr fun m => ?_
    simp [ε]
  let Z : ℕ → Set (Space n × (Fin 2 → ℝ)) := fun m => {p | ‖p.1‖ ≤ m ∧ g p.1 ≤ δ - ε m ∧
    φ p.1 ≤ (δ - ε m) * Real.exp (p.2 0) ∧ -(m:ℝ) ≤ p.2 0 ∧ p.2 0 ≤ L - ε m ∧
    -(m:ℝ) ≤ p.2 1 ∧ p.2 1 ≤ m}
  have c0 : Continuous fun p : Space n × (Fin 2 → ℝ) => p.2 0 := by fun_prop
  have c1 : Continuous fun p : Space n × (Fin 2 → ℝ) => p.2 1 := by fun_prop
  have cg : Continuous fun p : Space n × (Fin 2 → ℝ) => g p.1 := hg.comp continuous_fst
  have cφ : Continuous fun p : Space n × (Fin 2 → ℝ) => φ p.1 := hφ.comp continuous_fst
  have cn : Continuous fun p : Space n × (Fin 2 → ℝ) => ‖p.1‖ := continuous_fst.norm
  have ce : ∀ c : ℝ, Continuous fun p : Space n × (Fin 2 → ℝ) => c * Real.exp (p.2 0) :=
    fun c => continuous_const.mul (Real.continuous_exp.comp c0)
  refine ⟨Z, fun m => ?_, fun m => ?_, ?_, fun m y => ?_⟩
  · refine IsCompact.of_isClosed_subset ((isCompact_closedBall (0 : Space n) m).prod
      (isCompact_Icc (a := fun _ : Fin 2 => -((m:ℝ) + |L|)) (b := fun _ => (m:ℝ) + |L|))) ?_ ?_
    · exact (isClosed_le cn continuous_const).inter ((isClosed_le cg continuous_const).inter
        ((isClosed_le cφ (ce _)).inter ((isClosed_le continuous_const c0).inter
        ((isClosed_le c0 continuous_const).inter ((isClosed_le continuous_const c1).inter
        (isClosed_le c1 continuous_const))))))
    · rintro p ⟨h1, -, -, h4, h5, h6, h7⟩
      have h8 := abs_nonneg L
      have h9 := le_abs_self L
      have h10 := hε m
      have h11 : (0:ℝ) ≤ m := Nat.cast_nonneg m
      exact ⟨mem_closedBall_zero_iff.2 h1, Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩,
        Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩⟩
  · refine Set.Subset.trans ?_ (interior_maximal (s := Z (m+1)) (t := {p | ‖p.1‖ < (m:ℝ)+1 ∧
      g p.1 < δ - ε (m+1) ∧ φ p.1 < (δ - ε (m+1)) * Real.exp (p.2 0) ∧ -((m:ℝ)+1) < p.2 0 ∧
      p.2 0 < L - ε (m+1) ∧ -((m:ℝ)+1) < p.2 1 ∧ p.2 1 < (m:ℝ)+1}) ?_ ?_)
    · rintro p ⟨h1, h2, h3, h4, h5, h6, h7⟩
      have h8 := hεs m
      have h9 : (δ - ε m) * Real.exp (p.2 0) < (δ - ε (m+1)) * Real.exp (p.2 0) :=
        mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith⟩
    · rintro p ⟨h1, h2, h3, h4, h5, h6, h7⟩
      have h8 : (((m+1 : ℕ)):ℝ) = (m:ℝ) + 1 := by push_cast; ring
      refine ⟨?_, h2.le, h3.le, ?_, h5.le, ?_, ?_⟩ <;> rw [h8] <;> linarith
    · exact (isOpen_lt cn continuous_const).inter ((isOpen_lt cg continuous_const).inter
        ((isOpen_lt cφ (ce _)).inter ((isOpen_lt continuous_const c0).inter
        ((isOpen_lt c0 continuous_const).inter ((isOpen_lt continuous_const c1).inter
        (isOpen_lt c1 continuous_const))))))
  · ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨m, h1, h2, h3, h4, h5, h6, h7⟩
      have h8 := hε m
      have h9 : (δ - ε m) * Real.exp (p.2 0) < δ * Real.exp (p.2 0) :=
        mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      have t1 : Tendsto (fun m => δ - ε m) atTop (𝓝 δ) := by
        simpa using (tendsto_const_nhds (x := δ)).sub hεt
      have t2 : Tendsto (fun m => (δ - ε m) * Real.exp (p.2 0)) atTop
          (𝓝 (δ * Real.exp (p.2 0))) := t1.mul_const _
      have t3 : Tendsto (fun m => L - ε m) atTop (𝓝 L) := by
        simpa using (tendsto_const_nhds (x := L)).sub hεt
      have t4 : ∀ c : ℝ, ∀ᶠ m : ℕ in atTop, c ≤ m := fun c =>
        tendsto_natCast_atTop_atTop.eventually_ge_atTop c
      obtain ⟨m, e1, e2, e3, e4, e5, e6, e7⟩ := ((t4 ‖p.1‖).and ((t1.eventually_const_le h1).and
        ((t2.eventually_const_le h2).and ((t4 (-p.2 0)).and ((t3.eventually_const_le h3).and
        ((t4 (-p.2 1)).and (t4 (p.2 1)))))))).exists
      exact ⟨m, e1, e2, e3, by linarith, e5, by linarith, e7⟩
  · by_cases hy : ‖y‖ ≤ m ∧ g y ≤ δ - ε m
    · have hc : 0 < δ - ε m := sub_pos.2 (hεδ m)
      by_cases h0 : φ y ≤ 0
      · refine ⟨![-(m:ℝ), -(m:ℝ)], ![L - ε m, m], ?_⟩
        ext u
        have h1 : φ y ≤ (δ - ε m) * Real.exp (u 0) :=
          h0.trans (mul_pos hc (Real.exp_pos _)).le
        constructor
        · rintro ⟨-, -, -, h4, h5, h6, h7⟩
          exact ⟨Fin.forall_fin_two.2 ⟨h4, h6⟩, Fin.forall_fin_two.2 ⟨h5, h7⟩⟩
        · rintro ⟨h4, h5⟩
          exact ⟨hy.1, hy.2, h1, h4 0, h5 0, h4 1, h5 1⟩
      · refine ⟨![max (-(m:ℝ)) (Real.log (φ y / (δ - ε m))), -(m:ℝ)], ![L - ε m, m], ?_⟩
        ext u
        have h1 : φ y ≤ (δ - ε m) * Real.exp (u 0) ↔ Real.log (φ y / (δ - ε m)) ≤ u 0 := by
          rw [Real.log_le_iff_le_exp (div_pos (not_le.1 h0) hc), div_le_iff₀ hc, mul_comm]
        constructor
        · rintro ⟨-, -, h3, h4, h5, h6, h7⟩
          exact ⟨Fin.forall_fin_two.2 ⟨max_le h4 (h1.1 h3), h6⟩, Fin.forall_fin_two.2 ⟨h5, h7⟩⟩
        · rintro ⟨h4, h5⟩
          have h6 : max (-(m:ℝ)) (Real.log (φ y / (δ - ε m))) ≤ u 0 := h4 0
          exact ⟨hy.1, hy.2, h1.2 ((le_max_right _ _).trans h6), (le_max_left _ _).trans h6, h5 0,
            h4 1, h5 1⟩
    · refine ⟨fun _ => 1, fun _ => 0, ?_⟩
      ext u
      constructor
      · intro h; exact (hy ⟨h.1, h.2.1⟩).elim
      · intro h
        have h1 : (1:ℝ) ≤ 0 := (h.1 0).trans (h.2 0)
        exact absurd h1 (by norm_num)

/-- The coordinates `(v, u) ↦ (r (exp u) v, u)` near the end of the orbits. -/
noncomputable def sl_Q {n : ℕ} {r : ℂ → Space n → Space n}
    (hr : Continuous fun p : ℂ × Space n => r p.1 p.2) (act : ∀ s t v, r s (r t v) = r (s * t) v)
    (one : ∀ v, r 1 v = v) : (Space n × ℂ) ≃ₜ (Space n × (Fin 2 → ℝ)) where
  toFun p := (a r p, ![p.2.re, p.2.im])
  invFun p := (r (Complex.exp (-((p.2 0 : ℂ) + (p.2 1 : ℂ) * Complex.I))) p.1,
    (p.2 0 : ℂ) + (p.2 1 : ℂ) * Complex.I)
  left_inv p := by
    have h1 : ((![p.2.re, p.2.im] : Fin 2 → ℝ) 0 : ℂ) +
        ((![p.2.re, p.2.im] : Fin 2 → ℝ) 1 : ℂ) * Complex.I = p.2 := Complex.re_add_im p.2
    refine Prod.ext ?_ h1
    change r (Complex.exp (-(((![p.2.re, p.2.im] : Fin 2 → ℝ) 0 : ℂ) +
        ((![p.2.re, p.2.im] : Fin 2 → ℝ) 1 : ℂ) * Complex.I))) (a r p) = p.1
    rw [h1, a, act, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · change r (Complex.exp _) (r (Complex.exp (-_)) p.1) = p.1
      rw [act, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one]
    · refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · change ((p.2 0 : ℂ) + (p.2 1 : ℂ) * Complex.I).re = p.2 0
        simp
      · change ((p.2 0 : ℂ) + (p.2 1 : ℂ) * Complex.I).im = p.2 1
        simp
  continuous_toFun := by
    refine (sl_continuous_a hr).prodMk (continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · exact Complex.continuous_re.comp continuous_snd
    · exact Complex.continuous_im.comp continuous_snd
  continuous_invFun := by
    have h1 : Continuous fun p : Space n × (Fin 2 → ℝ) =>
        (p.2 0 : ℂ) + (p.2 1 : ℂ) * Complex.I := by fun_prop
    exact (hr.comp ((Complex.continuous_exp.comp h1.neg).prodMk continuous_fst)).prodMk h1

/-- Pulling back sections of `I` to `J`. -/
noncomputable def sl_Phi {k : Type} [Field k] {n : ℕ} {r : ℂ → Space n → Space n}
    {I K : SheafComplex k (Space n)} {J : SheafComplex k (Space n × ℂ)}
    {T : Type} [TopologicalSpace T] (M : Specialization r I J K) (W : Set (Space n × ℂ))
    (Q : Space n × ℂ → T) (i : ℤ) :
    (sl_ofSheaf I univ (id : Space n → Space n)).G i →+ (sl_ofSheaf J W Q).G i where
  toFun s := ⟨fun p => M.pull.map i p (s.1 (a r p)), by
    simp only [Submodule.mem_iInf]
    exact fun p _ => M.pull.sections i p s.1 (sl_mem s _ (mem_univ _))⟩
  map_zero' := Subtype.ext (funext fun p => map_zero (M.pull.map i p))
  map_add' s t := Subtype.ext (funext fun p => map_add (M.pull.map i p) _ _)

theorem sl_fam {k : Type} [Field k] {n : ℕ} {r : ℂ → Space n → Space n}
    {I K : SheafComplex k (Space n)} {J : SheafComplex k (Space n × ℂ)}
    (M : Specialization r I J K) (hI : FlabbyAlong I id univ)
    {W : Set (Space n × ℂ)} (hW : IsOpen W) (Q : (Space n × ℂ) ≃ₜ (Space n × (Fin 2 → ℝ)))
    (hQ : ∀ p, (Q p).1 = a r p) :
    Sys.Fam (sl_ofSheaf I univ (id : Space n → Space n)) (sl_ofSheaf J W Q) (Q '' W)
      (sl_Phi M W Q) := by
  have hN : ∀ {i : ℤ} (s : (sl_ofSheaf J W Q).G i) {v}, v ∈ W →
      (s ∈ (sl_ofSheaf J W Q).N i (Q v) ↔ s.1 v = 0) := fun s v hv =>
    sl_N_iff hW Q.injective.injOn (fun v _ => (Q.map_nhds_eq v).ge) s hv
  have hNI : ∀ {i : ℤ} (s : (sl_ofSheaf I univ (id : Space n → Space n)).G i) (v),
      (s ∈ (sl_ofSheaf I univ (id : Space n → Space n)).N i v ↔ s.1 v = 0) := fun s v =>
    sl_N_iff (q := id) isOpen_univ Function.injective_id.injOn (fun v _ => by rw [map_id]; rfl) s
      (mem_univ v)
  have hBJ : ∀ {i : ℤ} (s : (sl_ofSheaf J W Q).G (i+1)) {v}, v ∈ W →
      ((sl_ofSheaf J W Q).Bd (Q v) s ↔ ∃ w, s.1 v = J.d i v w) := fun s v hv =>
    sl_Bd_iff M.pull.flabby hW Q.injective.injOn (fun v _ => (Q.map_nhds_eq v).ge) s hv
  have hBI : ∀ {i : ℤ} (s : (sl_ofSheaf I univ (id : Space n → Space n)).G (i+1)) (v),
      ((sl_ofSheaf I univ (id : Space n → Space n)).Bd v s ↔ ∃ w, s.1 v = I.d i v w) :=
    fun s v => sl_Bd_iff (q := id) hI isOpen_univ Function.injective_id.injOn
      (fun v _ => by rw [map_id]; rfl) s (mem_univ v)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro i s _ ⟨v, hv, rfl⟩
    exact (hN _ hv).2 (sub_eq_zero.2 (sl_pull_d M i v _))
  · rintro i s _ ⟨v, hv, rfl⟩ h
    rw [hQ] at h
    exact (hN _ hv).2 ((congrArg (M.pull.map i v) ((hNI s _).1 h)).trans (map_zero _))
  · rintro i _ ⟨v, hv, rfl⟩ t ht
    obtain ⟨x, hx, τ, hτ⟩ := (sl_res M.pull v).2.2 i (t.1 v) ((hN _ hv).1 ht)
    obtain ⟨s, hs⟩ := sl_real hI univ (id : Space n → Space n) (a r v) x
    refine ⟨s, ?_, (hBJ _ hv).2 ⟨τ, ?_⟩⟩
    · rw [hQ]
      exact (hNI _ _).2 ((congrArg (I.d (i+1) (a r v)) hs).trans hx)
    · rw [hτ, ← hs]; rfl
  · rintro i _ ⟨v, hv, rfl⟩ s hs hb
    rw [hQ] at hs ⊢
    obtain ⟨τ, hτ⟩ := (hBJ _ hv).1 hb
    obtain ⟨w, hw⟩ := (sl_res M.pull v).2.1 i (s.1 (a r v)) ((hNI _ _).1 hs) τ hτ.symm
    exact (hBI s _).2 ⟨w, hw.symm⟩

/-- Every class of `J` at the end `(x, -∞)` comes from the stalk of `I` at `x`. -/
theorem sl_surj {k : Type} [Field k] {n : ℕ} {r : ℂ → Space n → Space n}
    {I K : SheafComplex k (Space n)} {J : SheafComplex k (Space n × ℂ)}
    (M : Specialization r I J K)
    (hform : (∀ t v, r t v = t • v) ∨ ∃ j, ∀ t v, r t v = scaleNormal j t v)
    (hI : FlabbyAlong I id univ) {x : Space n} (hx : r 0 x = x) (i : ℤ)
    (t : ∀ p, J.V (i+1) p) (ht : ∀ᶠ p in comap b (𝓝 (x, (0:ℂ))), t ∈ J.localSections (i+1) p)
    (hc : ∀ᶠ p in comap b (𝓝 (x, (0:ℂ))), J.d (i+1) p (t p) = 0) :
    ∃ s, (∀ v, s ∈ I.localSections (i+1) v) ∧ I.d (i+1) x (s x) = 0 ∧
      ∃ t' : ∀ p, J.V i p, (∀ᶠ p in comap b (𝓝 (x, (0:ℂ))), t' ∈ J.localSections i p) ∧
        ∀ᶠ p in comap b (𝓝 (x, (0:ℂ))),
          J.d i p (t' p) = t p - M.pull.map (i+1) p (s (a r p)) := by
  obtain ⟨hr, act, one, fix, g, φ, hg, hφ, hgφ⟩ := sl_form hform hx
  obtain ⟨ε, hε, hP⟩ := sl_tube.1 (ht.and hc)
  let W : Set (Space n × ℂ) := {p | ‖p.1 - x‖ < ε ∧ p.2.re < Real.log ε}
  have hW : IsOpen W := (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
    (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const)
  let Q := sl_Q hr act one
  have hQ : ∀ p, (Q p).1 = a r p := fun p => rfl
  have hΩ : Q '' W = {p | g p.1 < ε ∧ φ p.1 < ε * Real.exp (p.2 0) ∧ p.2 0 < Real.log ε} := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h1 := (hgφ ε hε v.1 v.2).1 hv.1
      exact ⟨h1.1, h1.2, hv.2⟩
    · obtain ⟨v, rfl⟩ := Q.surjective p
      rintro ⟨h1, h2, h3⟩
      exact ⟨v, ⟨(hgφ ε hε v.1 v.2).2 ⟨h1, h2⟩, h3⟩, rfl⟩
  obtain ⟨Z, hZ, hZi, hZu, hZb⟩ := sl_exhaust hg hφ hε (Real.log ε)
  have hN : ∀ {i : ℤ} (s : (sl_ofSheaf J W Q).G i) {v}, v ∈ W →
      (s ∈ (sl_ofSheaf J W Q).N i (Q v) ↔ s.1 v = 0) := fun s v hv =>
    sl_N_iff hW Q.injective.injOn (fun v _ => (Q.map_nhds_eq v).ge) s hv
  let t₀ : (sl_ofSheaf J W Q).G (i+1) := ⟨t, by
    simp only [Submodule.mem_iInf]
    exact fun p hp => (hP p hp).1⟩
  obtain ⟨s', t', h1, h2⟩ := (sl_fam M hI hW Q hQ).exact
    (sl_ofSheaf_flab hI isOpen_univ continuousOn_id)
    (sl_ofSheaf_flab M.pull.flabby hW Q.continuous.continuousOn) hZ hZi (hZu.trans hΩ.symm) hZb
    i 0 t₀ (fun p _ => by rw [map_zero]; exact AddSubgroup.zero_mem _) (by
      rintro _ ⟨v, hv, rfl⟩
      rw [map_zero, zero_sub]
      exact AddSubgroup.neg_mem _ ((hN _ hv).2 (hP v hv).2))
  refine ⟨s'.1, fun v => sl_mem s' v (mem_univ v), ?_, t'.1, sl_tube.2 ⟨ε, hε, fun p hp =>
    sl_mem t' p hp⟩, sl_tube.2 ⟨ε, hε, fun p hp => ?_⟩⟩
  · have hp : ((x, ((Real.log ε - 1 : ℝ) : ℂ)) : Space n × ℂ) ∈ W := by
      refine ⟨?_, ?_⟩
      · change ‖x - x‖ < ε
        rw [sub_self, norm_zero]; exact hε
      · change ((Real.log ε - 1 : ℝ) : ℂ).re < Real.log ε
        rw [Complex.ofReal_re]; linarith
    have h3 := h1 _ ⟨_, hp, rfl⟩
    rw [hQ, show a r (x, ((Real.log ε - 1 : ℝ) : ℂ)) = x from fix _, zero_sub] at h3
    obtain ⟨U, hU, h4⟩ := h3
    have h5 : -(I.d (i+1) x (s'.1 x)) = 0 := h4 x (mem_univ x) (mem_of_mem_nhds hU)
    exact neg_eq_zero.1 h5
  · have h3 : t p - M.pull.map (i+1) p (s'.1 (a r p)) - J.d i p (t'.1 p) = 0 :=
      (hN _ hp).1 (h2 _ ⟨p, hp, rfl⟩)
    exact (sub_eq_zero.1 h3).symm

/-- A class of `I` at `x` that dies in `J` at the end `(x, -∞)` is trivial. -/
theorem sl_inj {k : Type} [Field k] {n : ℕ} {r : ℂ → Space n → Space n}
    {I K : SheafComplex k (Space n)} {J : SheafComplex k (Space n × ℂ)}
    (M : Specialization r I J K)
    (hform : (∀ t v, r t v = t • v) ∨ ∃ j, ∀ t v, r t v = scaleNormal j t v)
    {x : Space n} (hx : r 0 x = x) (i : ℤ) (s : ∀ v, I.V (i+1) v) (hs : I.d (i+1) x (s x) = 0)
    (t : ∀ p, J.V i p) (ht : ∀ᶠ p in comap b (𝓝 (x, (0:ℂ))),
      J.d i p (t p) = M.pull.map (i+1) p (s (a r p))) : ∃ w, I.d i x w = s x := by
  obtain ⟨-, -, -, fix, -⟩ := sl_form hform hx
  obtain ⟨ε, hε, hP⟩ := sl_tube.1 ht
  have h1 := hP (x, ((Real.log ε - 1 : ℝ) : ℂ)) ⟨by
      change ‖x - x‖ < ε
      rw [sub_self, norm_zero]; exact hε, by
      change ((Real.log ε - 1 : ℝ) : ℂ).re < Real.log ε
      rw [Complex.ofReal_re]; linarith⟩
  have h2 : a r (x, ((Real.log ε - 1 : ℝ) : ℂ)) = x := fix _
  have key : ∀ y, y = x → I.d (i+1) y (s y) = 0 := by rintro _ rfl; exact hs
  have key2 : ∀ y, y = x → (∃ w, I.d i y w = s y) → ∃ w, I.d i x w = s x := by
    rintro _ rfl h; exact h
  exact key2 _ h2 ((sl_res M.pull _).2.1 i _ (key _ h2) _ h1)

theorem sl_L {n : ℕ} {x : Space n} {P : Space n × ℂ → Prop} :
    (∀ᶠ z in comap Prod.fst (𝓝 x) ⊓ 𝓟 (Slice (Space n)), P z) ↔ ∀ᶠ v in 𝓝 x, P (v, 0) := by
  rw [eventually_inf_principal, eventually_comap]
  constructor
  · intro h; exact h.mono fun v hv => hv (v, 0) rfl rfl
  · intro h
    refine h.mono fun v hv => ?_
    rintro ⟨v', w⟩ rfl hw
    have hw' : w = 0 := hw
    subst hw'
    exact hv

/-- Sections near `x` on the slice are given by sections near `x`. -/
theorem sl_germ {k : Type} [Field k] {n : ℕ} {F : SheafComplex k (Space n)} {x : Space n}
    {i : ℤ} {s : ∀ q : Space n × ℂ, F.V i q.1}
    (hs : (Over F Prod.fst (Slice (Space n)) x).valid i s) :
    ∃ t ∈ F.localSections i x, ∀ᶠ v in 𝓝 x, s (v, 0) = t v := by
  obtain ⟨U, hU, hUo, h⟩ := hs
  obtain ⟨t, ht, h1⟩ := h (x, 0) ⟨rfl, (mem_of_mem_nhds hU : x ∈ U)⟩
  refine ⟨t, ht, ?_⟩
  have h2 : Tendsto (fun v : Space n => (v, (0:ℂ))) (𝓝 x)
      (𝓝[Slice (Space n) ∩ Prod.fst ⁻¹' U] (x, 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_id.prodMk continuous_const).tendsto x, ?_⟩
    filter_upwards [hU] with v hv
    exact ⟨rfl, hv⟩
  exact h2.eventually h1

theorem sl_valid {k : Type} [Field k] {n : ℕ} {F : SheafComplex k (Space n)} {x : Space n}
    {i : ℤ} {t : ∀ v, F.V i v} (ht : t ∈ F.localSections i x) :
    (Over F Prod.fst (Slice (Space n)) x).valid i (fun q => t q.1) := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (F.nearby i x t ht)
  exact ⟨U, hUo.mem_nhds hxU, hUo, fun y hy => ⟨t, hU _ hy.2, Eventually.of_forall fun _ => rfl⟩⟩

theorem sl_a_tendsto {n : ℕ} {x : Space n} {r : ℂ → Space n → Space n}
    (hr : Continuous fun p : ℂ × Space n => r p.1 p.2) (hx : r 0 x = x) :
    Tendsto (a r) (comap b (𝓝 (x, (0:ℂ)))) (𝓝 x) := by
  have h : Tendsto (fun p : Space n × ℂ => r p.2 p.1) (𝓝 (x, 0)) (𝓝 (r 0 x)) :=
    (hr.comp (continuous_snd.prodMk continuous_fst)).tendsto (x, (0:ℂ))
  rw [hx] at h
  exact h.comp tendsto_comap

theorem sl_T {k : Type} [Field k] {n : ℕ} {x : Space n} {r : ℂ → Space n → Space n} {I K : SheafComplex k (Space n)}
    {J : SheafComplex k (Space n × ℂ)} (M : Specialization r I J K)
    (ha : Tendsto (a r) (comap b (𝓝 (x, (0:ℂ)))) (𝓝 x)) {i : ℤ}
    {s : ∀ q : Space n × ℂ, I.V i q.1} {t : ∀ v, I.V i v} (h : ∀ᶠ v in 𝓝 x, s (v, 0) = t v) :
    Transfer M (fun _ _ => 0) i s (x, 0) =
      M.sp i x (fun p => M.pull.map i p (t (a r p))) :=
  sl_sp_congr M ((ha.eventually h).mono fun p hp => congrArg (M.pull.map i p) hp)

/-- The ordinary comparison: `I_x → K_x` is a quasi-isomorphism at fixed points of `r 0`. -/
theorem slice_quasi {k : Type} [Field k] {n : ℕ} {r : ℂ → Space n → Space n}
    {I K : SheafComplex k (Space n)} {J : SheafComplex k (Space n × ℂ)}
    (M : Specialization r I J K)
    (hform : (∀ t v, r t v = t • v) ∨ ∃ j, ∀ t v, r t v = scaleNormal j t v)
    (hI : FlabbyAlong I id univ)
    {x : Space n} (hx : r 0 x = x)
    (hch : (Over I Prod.fst (Slice (Space n)) x).Chain (Over K Prod.fst (Slice (Space n)) x)
      (Transfer M fun _ _ => 0)) :
    (Over I Prod.fst (Slice (Space n)) x).QuasiIso (Over K Prod.fst (Slice (Space n)) x)
      (Transfer M fun _ _ => 0) := by
  have ha := sl_a_tendsto (sl_form hform hx).1 hx
  have hval : ∀ {i : ℤ} {t : ∀ v, I.V i v}, t ∈ I.localSections i x →
      (Push J b (x, 0)).valid i (fun p => M.pull.map i p (t (a r p))) := fun {i t} ht =>
    (ha.eventually (I.nearby i x t ht)).mono fun p hp => M.pull.sections i p t hp
  have hcl : ∀ {i : ℤ} {t : ∀ v, I.V i v}, t ∈ I.localSections i x → I.d i x (t x) = 0 →
      ∀ᶠ p in comap b (𝓝 (x, (0:ℂ))), J.d i p (M.pull.map i p (t (a r p))) = 0 :=
    fun {i t} ht h0 =>
    (ha.eventually (I.uniqueGerm (i+1) x _ (I.differential i x t ht) h0)).mono fun p hp =>
      (sl_pull_d M i p _).trans ((congrArg (M.pull.map (i+1) p) hp).trans (map_zero _))
  refine ⟨hch, fun i => ⟨?_, ?_⟩⟩
  · rintro s ⟨hs, hs0⟩ ⟨τ, -, hτ⟩
    obtain ⟨t, ht, hst⟩ := sl_germ hs
    have h0 : I.d (i+1) x (t x) = 0 := by
      have h1 : I.d (i+1) x (s (x, 0)) = 0 := (sl_L.1 hs0).self_of_nhds
      have h2 : s (x, 0) = t x := hst.self_of_nhds
      rwa [h2] at h1
    have h1 : K.d i x (τ (x, 0)) = M.sp (i+1) x (fun p => M.pull.map (i+1) p (t (a r p))) :=
      ((sl_L.1 hτ).self_of_nhds :
        K.d i x (τ (x, 0)) = Transfer M (fun _ _ => 0) (i+1) s (x, 0)).trans (sl_T M ha hst)
    obtain ⟨t', -, h2⟩ := ((M.quasi x).2 i).1 _ ⟨hval ht, hcl ht h0⟩
      ⟨fun _ => τ (x, 0), trivial, eventually_top.2 fun _ => h1⟩
    obtain ⟨w, hw⟩ := sl_inj M hform hx i t h0 t' h2
    obtain ⟨σ, hσ, hσx⟩ := I.realize i x w
    refine ⟨fun q => σ q.1, sl_valid hσ, sl_L.2 ?_⟩
    have h3 := I.uniqueGerm (i+1) x _
      ((I.localSections (i+1) x).sub_mem (I.differential i x σ hσ) ht)
      (by change I.d i x (σ x) - t x = 0; rw [hσx, hw, sub_self])
    filter_upwards [h3, hst] with v h4 h5
    exact (sub_eq_zero.1 h4).trans h5.symm
  · rintro κ ⟨hκ, hκ0⟩
    obtain ⟨t, ht, hκt⟩ := sl_germ hκ
    have h0 : K.d (i+1) x (t x) = 0 := by
      have h1 : K.d (i+1) x (κ (x, 0)) = 0 := (sl_L.1 hκ0).self_of_nhds
      have h2 : κ (x, 0) = t x := hκt.self_of_nhds
      rwa [h2] at h1
    obtain ⟨P, ⟨hP, hP0⟩, w, -, hw⟩ := ((M.quasi x).2 i).2 (fun _ => t x)
      ⟨trivial, eventually_top.2 fun _ => h0⟩
    obtain ⟨w', hw'⟩ : ∃ w' : K.V i x, K.d i x w' = t x - M.sp (i+1) x P :=
      ⟨w (), eventually_top.1 hw ()⟩
    obtain ⟨s, hs, hs0, t', ht', h1⟩ := sl_surj M hform hI hx i P hP hP0
    have hsv := sl_valid (hs x)
    refine ⟨fun q => s q.1, ⟨hsv, sl_L.2
      (I.uniqueGerm (i+1+1) x _ (I.differential (i+1) x s (hs x)) hs0)⟩, ?_⟩
    obtain ⟨t₁, ht₁, h2⟩ := sl_germ (hch (i+1) _ hsv).1
    have h3 : t₁ x = M.sp (i+1) x (fun p => M.pull.map (i+1) p (s (a r p))) :=
      h2.self_of_nhds.symm.trans (sl_T M ha (Eventually.of_forall fun _ => rfl))
    have h4 : K.d i x (M.sp i x t') = M.sp (i+1) x P - t₁ x := by
      rw [h3]
      exact ((sl_sp_d M ht').trans (sl_sp_congr M h1)).trans (map_sub (M.sp (i+1) x) P _)
    obtain ⟨ω, hω, hωx⟩ := K.realize i x (w' + M.sp i x t')
    refine ⟨fun q => ω q.1, sl_valid hω, sl_L.2 ?_⟩
    have h5 := K.uniqueGerm (i+1) x _
      ((K.localSections (i+1) x).sub_mem (K.differential i x ω hω)
        ((K.localSections (i+1) x).sub_mem ht ht₁))
      (by change K.d i x (ω x) - (t x - t₁ x) = 0; rw [hωx, map_add, hw', h4]; abel)
    filter_upwards [h5, hκt, h2] with v h6 h7 h8
    have h9 : K.d i v (ω v) = t v - t₁ v := sub_eq_zero.1 h6
    exact h9.trans (congrArg₂ (fun c c' : K.V (i+1) v => c - c') h7.symm h8.symm)

end Cone

section Master
variable {k : Type} [Field k] {n : ℕ} {r : ℂ → Space n → Space n}
  {I K : SheafComplex k (Space n)} {J : SheafComplex k (Space n × ℂ)}

/-- Standing hypotheses on the action `r` and the homogeneous function `f`. -/
structure Act (r : ℂ → Space n → Space n) (f : Space n → ℂ) : Prop where
  cont_r : Continuous fun p : ℂ × Space n => r p.1 p.2
  cont_f : Continuous f
  hom : ∀ t v, f (r t v) = t * f v
  act : ∀ s t v, r s (r t v) = r (s * t) v
  one : ∀ v, r 1 v = v

/-- Points `(v, w)` of the cover whose orbit meets `{f = 1}` in `S`, with `Re w < h`. -/
def Wh (r : ℂ → Space n → Space n) (f : Space n → ℂ) (S : Set (Space n)) (h : Space n → EReal) :
    Set (Space n × ℂ) :=
  {c | c ∈ Cover f ∧ r (f c.1)⁻¹ c.1 ∈ S ∧ (c.2.re : EReal) < h (r (f c.1)⁻¹ c.1)}

/-- `s` is closed near the end of every orbit through `S`. -/
def ClosedEnd (I : SheafComplex k (Space n)) (r : ℂ → Space n → Space n) (f : Space n → ℂ)
    (S : Set (Space n)) (i : ℤ) (s : ∀ c : Space n × ℂ, I.V i c.1) : Prop :=
  ∀ σ ∈ S, ∀ᶠ p in comap b (𝓝 (σ, 0)), I.d i _ (s (a r p, LiftLog f (σ, 0) p)) = 0

/-- The point of the orbit on `{f = 1}`. -/
noncomputable def ms_pi (r : ℂ → Space n → Space n) (f : Space n → ℂ) (c : Space n × ℂ) : Space n :=
  r (f c.1)⁻¹ c.1

/-- The end of the orbit of `σ` in the cover. -/
noncomputable def ms_E (r : ℂ → Space n → Space n) (f : Space n → ℂ) (σ : Space n) : Filter (Space n × ℂ) :=
  comap (fun c : Space n × ℂ => (ms_pi r f c, f c.1)) (𝓝 (σ, 0)) ⊓ 𝓟 (Cover f)

theorem ms_cov (f : Space n → ℂ) : Cov f univ = Cover f := by
  ext c; simp [Cov]

theorem ms_ne {f : Space n → ℂ} {c : Space n × ℂ} (hc : c ∈ Cover f) : f c.1 ≠ 0 := by
  have h : f c.1 = Complex.exp c.2 := hc
  rw [h]; exact Complex.exp_ne_zero _

theorem ms_end {f : Space n → ℂ} (hA : Act r f) {c : Space n × ℂ} (hc : c ∈ Cover f) :
    map (fun p => (a r p, LiftLog f c p)) (comap b (𝓝 (c.1, 0))) = ms_E r f (ms_pi r f c) := by
  have hfc : f c.1 = Complex.exp c.2 := hc
  have hc0 : f c.1 ≠ 0 := ms_ne hc
  have hb0 : Tendsto (b : Space n × ℂ → Space n × ℂ) (comap b (𝓝 (c.1, 0))) (𝓝 (c.1, 0)) :=
    tendsto_comap
  have hb1 : Tendsto (fun p : Space n × ℂ => p.1) (comap b (𝓝 (c.1, 0))) (𝓝 c.1) :=
    show Tendsto (Prod.fst ∘ (b : Space n × ℂ → Space n × ℂ)) _ _ from
      (continuous_fst.tendsto (c.1, (0:ℂ))).comp hb0
  have hb2 : Tendsto (fun p : Space n × ℂ => Complex.exp p.2) (comap b (𝓝 (c.1, 0))) (𝓝 0) :=
    show Tendsto (Prod.snd ∘ (b : Space n × ℂ → Space n × ℂ)) _ _ from
      (continuous_snd.tendsto (c.1, (0:ℂ))).comp hb0
  have hf1 : Tendsto (fun p : Space n × ℂ => f p.1) (comap b (𝓝 (c.1, 0))) (𝓝 (f c.1)) :=
    (hA.cont_f.tendsto _).comp hb1
  have hne : ∀ᶠ p : Space n × ℂ in comap b (𝓝 (c.1, 0)), f p.1 ≠ 0 := hf1.eventually_ne hc0
  have hfa : ∀ p : Space n × ℂ, f (a r p) = Complex.exp p.2 * f p.1 := fun p => hA.hom _ _
  have h1 : Tendsto (fun p => (a r p, LiftLog f c p)) (comap b (𝓝 (c.1, 0)))
      (ms_E r f (ms_pi r f c)) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · have h2 : Tendsto (fun p : Space n × ℂ => (r (f p.1)⁻¹ p.1, Complex.exp p.2 * f p.1))
          (comap b (𝓝 (c.1, 0))) (𝓝 (r (f c.1)⁻¹ c.1, 0)) := by
        refine Tendsto.prodMk_nhds ?_ ?_
        · exact (hA.cont_r.tendsto ((f c.1)⁻¹, c.1)).comp ((hf1.inv₀ hc0).prodMk_nhds hb1)
        · simpa using hb2.mul hf1
      refine h2.congr fun p => ?_
      have h3 : r (f (a r p))⁻¹ (a r p) = r (f p.1)⁻¹ p.1 := by
        rw [hfa]
        change r _ (r _ _) = _
        rw [hA.act]
        congr 1
        rw [mul_inv]
        have := Complex.exp_ne_zero p.2
        field_simp
      change _ = (r (f (a r p))⁻¹ (a r p), f (a r p))
      rw [h3, hfa]
    · filter_upwards [hne] with p hp
      change f (a r p) = Complex.exp (c.2 + Complex.log (f p.1 / f c.1) + p.2)
      rw [hfa, Complex.exp_add, Complex.exp_add, Complex.exp_log (div_ne_zero hp hc0), ← hfc]
      field_simp
  have h2 : Tendsto (fun c' : Space n × ℂ => (r (f c.1) (ms_pi r f c'), c'.2 - c.2))
      (ms_E r f (ms_pi r f c)) (comap b (𝓝 (c.1, 0))) := by
    refine tendsto_comap_iff.2 ?_
    have h3 : Tendsto (fun c' : Space n × ℂ => (ms_pi r f c', f c'.1)) (ms_E r f (ms_pi r f c))
        (𝓝 (ms_pi r f c, 0)) := tendsto_comap.mono_left inf_le_left
    have h4 := (continuous_fst.tendsto _).comp h3
    have h5 := (continuous_snd.tendsto _).comp h3
    have h6 : Tendsto (fun c' : Space n × ℂ => (r (f c.1) (ms_pi r f c'), f c'.1 / f c.1))
        (ms_E r f (ms_pi r f c)) (𝓝 (c.1, 0)) := by
      refine Tendsto.prodMk_nhds ?_ ?_
      · have h7 := (hA.cont_r.tendsto (f c.1, ms_pi r f c)).comp (tendsto_const_nhds.prodMk_nhds h4)
        have h8 : r (f c.1) (ms_pi r f c) = c.1 := by
          rw [ms_pi, hA.act, mul_inv_cancel₀ hc0, hA.one]
        simp only [h8] at h7
        exact h7
      · simpa using h5.div_const (f c.1)
    refine h6.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self (Cover f))] with c' hc'
    have h9 : f c'.1 = Complex.exp c'.2 := hc'
    simp only [Function.comp, b]
    rw [Complex.exp_sub, ← hfc, ← h9]
  refine le_antisymm h1 ?_
  have h3 : ((fun p => (a r p, LiftLog f c p)) ∘
      fun c' : Space n × ℂ => (r (f c.1) (ms_pi r f c'), c'.2 - c.2)) =ᶠ[ms_E r f (ms_pi r f c)]
      id := by
    filter_upwards [mem_inf_of_right (mem_principal_self (Cover f))] with c' hc'
    have h9 : f c'.1 = Complex.exp c'.2 := hc'
    have h10 := ms_ne hc'
    refine Prod.ext ?_ ?_
    · change r (Complex.exp (c'.2 - c.2)) (r (f c.1) (r (f c'.1)⁻¹ c'.1)) = c'.1
      rw [hA.act, hA.act, Complex.exp_sub, ← hfc, ← h9]
      have : f c'.1 / f c.1 * f c.1 * (f c'.1)⁻¹ = 1 := by field_simp
      rw [this, hA.one]
    · change c.2 + Complex.log (f (r (f c.1) (r (f c'.1)⁻¹ c'.1)) / f c.1) + (c'.2 - c.2) = c'.2
      rw [hA.hom, hA.hom, inv_mul_cancel₀ h10, mul_one, div_self hc0, Complex.log_one]
      ring
  calc ms_E r f (ms_pi r f c) = map id (ms_E r f (ms_pi r f c)) := map_id.symm
    _ = map (fun p => (a r p, LiftLog f c p)) (map (fun c' : Space n × ℂ =>
        (r (f c.1) (ms_pi r f c'), c'.2 - c.2)) (ms_E r f (ms_pi r f c))) := by
      rw [map_map]; exact (map_congr h3).symm
    _ ≤ _ := map_mono h2

theorem ms_end_iff {f : Space n → ℂ} (hA : Act r f) {c : Space n × ℂ} (hc : c ∈ Cover f)
    {P : Space n × ℂ → Prop} :
    (∀ᶠ p in comap b (𝓝 (c.1, 0)), P (a r p, LiftLog f c p)) ↔
      ∀ᶠ c' in ms_E r f (ms_pi r f c), P c' := by
  rw [← ms_end hA hc, eventually_map]

theorem ms_E_open {f : Space n → ℂ} {σ : Space n} {P : Space n × ℂ → Prop} :
    (∀ᶠ c in ms_E r f σ, P c) ↔ ∃ T : Set (Space n × ℂ), IsOpen T ∧ (σ, 0) ∈ T ∧
      ∀ c ∈ Cover f, (ms_pi r f c, f c.1) ∈ T → P c := by
  rw [ms_E, eventually_inf_principal, eventually_comap]
  constructor
  · intro h
    obtain ⟨T, h1, h2, h3⟩ := mem_nhds_iff.1 h
    exact ⟨T, h2, h3, fun c hc hT => h1 hT c rfl hc⟩
  · rintro ⟨T, h1, h2, h3⟩
    filter_upwards [h1.mem_nhds h2] with z hz c hc hc'
    exact h3 c hc' (hc ▸ hz)

theorem ms_E_ev {f : Space n → ℂ} {σ : Space n} {P : Space n × ℂ → Prop}
    (h : ∀ᶠ c in ms_E r f σ, P c) : ∀ᶠ σ' in 𝓝 σ, ∀ᶠ c in ms_E r f σ', P c := by
  obtain ⟨T, h1, h2, h3⟩ := ms_E_open.1 h
  have hc : Continuous fun σ' : Space n => (σ', (0:ℂ)) := by fun_prop
  filter_upwards [(h1.preimage hc).mem_nhds h2] with σ' h4
  exact ms_E_open.2 ⟨T, h1, h4, h3⟩

theorem ms_E_pi {f : Space n → ℂ} {σ : Space n} : Tendsto (ms_pi r f) (ms_E r f σ) (𝓝 σ) :=
  (continuous_fst.tendsto (σ, (0:ℂ))).comp (tendsto_comap.mono_left inf_le_left)

theorem ms_E_cov {f : Space n → ℂ} {σ : Space n} : ∀ᶠ c in ms_E r f σ, c ∈ Cover f :=
  mem_inf_of_right (mem_principal_self _)

theorem ms_pi_one {f : Space n → ℂ} (hA : Act r f) {c : Space n × ℂ} (hc : c ∈ Cover f) :
    f (ms_pi r f c) = 1 := by
  rw [ms_pi, hA.hom, inv_mul_cancel₀ (ms_ne hc)]

theorem ms_pi_cont {f : Space n → ℂ} (hA : Act r f) {c : Space n × ℂ} (hc : c ∈ Cover f) :
    ContinuousAt (ms_pi r f) c := by
  have h1 : ContinuousAt (fun c : Space n × ℂ => ((f c.1)⁻¹, c.1)) c :=
    ((hA.cont_f.comp continuous_fst).continuousAt.inv₀ (ms_ne hc)).prodMk continuousAt_fst
  exact ContinuousAt.comp (f := fun c : Space n × ℂ => ((f c.1)⁻¹, c.1))
    (g := fun p : ℂ × Space n => r p.1 p.2) hA.cont_r.continuousAt h1

theorem ms_base {f : Space n → ℂ} (hA : Act r f) :
    Base r f univ (fun _ => ()) (fun _ => ()) where
  cont_r := hA.cont_r
  cont_f := hA.cont_f
  hom := hA.hom
  open_Y := isOpen_univ
  inv_Y := fun _ _ _ _ => trivial
  cont_q := fun _ _ _ => continuousAt_const
  cont_q' := fun _ _ _ => continuousAt_const
  lim := fun _ _ _ => tendsto_const_nhds

theorem ms_base' {f : Space n → ℂ} (hA : Act r f) :
    Base r f univ (fun v => (r (f v)⁻¹ v, f v)) (fun v => (r (f v)⁻¹ v, (0:ℂ))) where
  cont_r := hA.cont_r
  cont_f := hA.cont_f
  hom := hA.hom
  open_Y := isOpen_univ
  inv_Y := fun _ _ _ _ => trivial
  cont_q := fun v _ hv => by
    have h1 : ContinuousAt (fun v : Space n => ((f v)⁻¹, v)) v :=
      (hA.cont_f.continuousAt.inv₀ hv).prodMk continuousAt_id
    exact (ContinuousAt.comp (f := fun v : Space n => ((f v)⁻¹, v))
      (g := fun p : ℂ × Space n => r p.1 p.2) hA.cont_r.continuousAt h1).prodMk
      hA.cont_f.continuousAt
  cont_q' := fun v _ hv => by
    have h1 : ContinuousAt (fun v : Space n => ((f v)⁻¹, v)) v :=
      (hA.cont_f.continuousAt.inv₀ hv).prodMk continuousAt_id
    exact (ContinuousAt.comp (f := fun v : Space n => ((f v)⁻¹, v))
      (g := fun p : ℂ × Space n => r p.1 p.2) hA.cont_r.continuousAt h1).prodMk
      continuousAt_const
  lim := fun v _ hv => by
    have hc : (v, Complex.log (f v)) ∈ Cover f := (Complex.exp_log hv).symm
    have h1 := (ms_end hA hc).le
    exact tendsto_comap_iff.1 (tendsto_inf.1 h1).1

/-- The comparison map only sees the end of the orbit. -/
theorem ms_S_zero (M : Specialization r I J K) {f : Space n → ℂ} (hA : Act r f) {i : ℤ}
    (s : ↥(secOn I (Cov f univ) i)) {c : Space n × ℂ} (hc : c ∈ Cov f univ)
    (h : ∀ᶠ c' in ms_E r f (ms_pi r f c), s.1 c' = 0) : Transfer M (LiftLog f) i s.1 c = 0 := by
  obtain ⟨T, h1, h2, h3⟩ := ms_E_open.1 h
  exact transfer_local M (ms_base' hA) i s.1 s.2 T h1 (fun c' hc' hT => h3 c' hc'.1 hT) c hc h2

theorem ms_S_near (M : Specialization r I J K) {f : Space n → ℂ} (hA : Act r f) {i : ℤ}
    (s : ↥(secOn I (Cov f univ) i)) {σ : Space n} (h : ∀ᶠ c in ms_E r f σ, s.1 c = 0) :
    ∀ᶠ σ' in 𝓝 σ, ∀ c ∈ Cov f univ, ms_pi r f c = σ' → Transfer M (LiftLog f) i s.1 c = 0 := by
  filter_upwards [ms_E_ev h] with σ' h1 c hc hcσ
  exact ms_S_zero M hA s hc (hcσ ▸ h1)

theorem ms_extend {F : SheafComplex k (Space n)} {f : Space n → ℂ}
    (hF : FlabbyAlong F Prod.fst (Cover f)) {i : ℤ} {D : Set (Space n × ℂ)} (hD : D ⊆ Cov f univ)
    (hDo : ∀ c ∈ D, ∀ᶠ c' in 𝓝 c, c' ∈ Cov f univ → c' ∈ D) (s : ∀ c : Space n × ℂ, F.V i c.1)
    (hs : On F Prod.fst D i s) : ∃ t : ↥(secOn F (Cov f univ) i), ∀ c ∈ D, t.1 c = s c := by
  have hU : IsOpen {c | ∀ᶠ c' in 𝓝 c, c' ∈ Cov f univ → c' ∈ D} :=
    isOpen_iff_mem_nhds.2 fun c hc => eventually_eventually_nhds.2 hc
  have hDU : Cover f ∩ {c | ∀ᶠ c' in 𝓝 c, c' ∈ Cov f univ → c' ∈ D} = D := by
    ext c
    constructor
    · rintro ⟨h1, h2⟩
      exact h2.self_of_nhds ⟨h1, trivial⟩
    · exact fun h => ⟨(hD h).1, hDo c h⟩
  obtain ⟨t, h1, h2⟩ := hF i _ hU s (by rw [hDU]; exact hs)
  rw [hDU] at h2
  refine ⟨⟨t, ?_⟩, h2⟩
  change On F Prod.fst (Cov f univ) i t
  rw [ms_cov]; exact h1

theorem ms_glue_fam {F : SheafComplex k (Space n)} {f : Space n → ℂ}
    (hF : FlabbyAlong F Prod.fst (Cover f)) {i : ℤ} {ι : Type} (W : ι → Set (Space n × ℂ))
    (s : ι → ↥(secOn F (Cov f univ) i))
    (hW : ∀ j, ∀ c ∈ W j, c ∈ Cov f univ → ∀ᶠ c' in 𝓝 c, c' ∈ Cov f univ → c' ∈ W j)
    (h : ∀ j l, ∀ c ∈ W j ∩ W l, c ∈ Cov f univ → (s j).1 c = (s l).1 c) :
    ∃ t : ↥(secOn F (Cov f univ) i), ∀ j, ∀ c ∈ W j, c ∈ Cov f univ → t.1 c = (s j).1 c := by
  classical
  let u : ∀ c : Space n × ℂ, F.V i c.1 := fun c =>
    if hc : ∃ j, c ∈ W j then (s hc.choose).1 c else 0
  have hu : ∀ j, ∀ c ∈ W j, c ∈ Cov f univ → u c = (s j).1 c := by
    intro j c hc hc'
    have h1 : ∃ j, c ∈ W j := ⟨j, hc⟩
    simp only [u, dif_pos h1]
    exact h _ _ c ⟨h1.choose_spec, hc⟩ hc'
  obtain ⟨t, ht⟩ := ms_extend hF (D := {c | c ∈ Cov f univ ∧ ∃ j, c ∈ W j}) (fun c hc => hc.1)
    (by
      rintro c ⟨hc, j, hj⟩
      filter_upwards [hW j c hj hc] with c' h1 h2
      exact ⟨h2, j, h1 h2⟩) u (by
      rintro c ⟨hc, j, hj⟩
      obtain ⟨t, ht, h1⟩ := (s j).2 c hc
      refine ⟨t, ht, ?_⟩
      rw [eventually_nhdsWithin_iff] at h1 ⊢
      filter_upwards [h1, hW j c hj hc] with c' h2 h3 h4
      rw [hu j c' (h3 h4.1) h4.1, h2 h4.1])
  exact ⟨t, fun j c hc hc' => (ht c ⟨hc', j, hc⟩).trans (hu j c hc hc')⟩

theorem ms_germ {F : SheafComplex k (Space n)} {f : Space n → ℂ} {i : ℤ}
    (u : ↥(secOn F (Cov f univ) i)) {c : Space n × ℂ} (hc : c ∈ Cov f univ) (h : u.1 c = 0) :
    ∀ᶠ c' in 𝓝 c, c' ∈ Cov f univ → u.1 c' = 0 := by
  obtain ⟨t, ht, h1⟩ := u.2 c hc
  have h2 : t c.1 = 0 := (h1.self_of_nhdsWithin hc).symm.trans h
  filter_upwards [eventually_nhdsWithin_iff.1 h1,
    (continuous_fst.tendsto c).eventually (F.uniqueGerm i c.1 t ht h2)] with c' h3 h4 h5
  rw [h3 h5]; exact h4

theorem ms_ext {F : SheafComplex k (Space n)} {f : Space n → ℂ}
    (hF : FlabbyAlong F Prod.fst (Cover f)) {i : ℤ} {c : Space n × ℂ} (hc : c ∈ Cov f univ)
    (v : F.V i c.1) : ∃ u : ↥(secOn F (Cov f univ) i), u.1 c = v := by
  obtain ⟨t, ht, rfl⟩ := F.realize i c.1 v
  obtain ⟨u, hu⟩ := ms_extend hF
    (D := {c' | c' ∈ Cov f univ ∧ ∀ᶠ y in 𝓝 c'.1, t ∈ F.localSections i y}) (fun c hc => hc.1)
    (by
      rintro c' ⟨h1, h2⟩
      filter_upwards [(continuous_fst.tendsto c').eventually (eventually_eventually_nhds.2 h2)]
        with c'' h3 h4
      exact ⟨h4, h3⟩) (fun c' => t c'.1) (by
      rintro c' ⟨h1, h2⟩
      exact ⟨t, h2.self_of_nhds, Eventually.of_forall fun _ => rfl⟩)
  exact ⟨u, hu c ⟨hc, F.nearby i c.1 t ht⟩⟩

/-- Gluing of germs at the ends of the orbits. -/
theorem ms_end_glue {f : Space n → ℂ} (hA : Act r f) (hI : FlabbyAlong I Prod.fst (Cover f)) {i : ℤ}
    {ι : Type} (V : ι → Set (Space n)) (hV : ∀ j, IsOpen (V j)) (s : ι → ↥(secOn I (Cov f univ) i))
    (h : ∀ j l, ∀ σ ∈ V j ∩ V l, ∀ᶠ c in ms_E r f σ, (s j).1 c = (s l).1 c) :
    ∃ t : ↥(secOn I (Cov f univ) i), ∀ j, ∀ σ ∈ V j, ∀ᶠ c in ms_E r f σ, t.1 c = (s j).1 c := by
  classical
  let Y' : Set (Space n) := ⋃ j, V j
  have hY : IsOpen Y' := isOpen_iUnion hV
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ := precise_refinement
    (fun j => (Subtype.val ⁻¹' V j : Set Y')) (fun j => (hV j).preimage continuous_subtype_val)
    (by ext y; have := mem_iUnion.1 y.2; simpa using this)
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_iUnion_eq_closed_subset hv1 (fun x => hv3.point_finite x) hv2
  have hFl : LocallyFinite F := hv3.subset hF3
  have hα : ∀ y : Y', ∃ j, y ∈ F j := fun y => mem_iUnion.1 (hF1 ▸ mem_univ y)
  choose α hα using hα
  have key : ∀ y : Y', ∃ T : Set (Space n × ℂ), IsOpen T ∧ (y.1, 0) ∈ T ∧ ∀ c ∈ Cover f,
      (ms_pi r f c, f c.1) ∈ T → ∃ hy : ms_pi r f c ∈ Y', ∀ j, (⟨_, hy⟩ : Y') ∈ F j →
        (s j).1 c = (s (α y)).1 c := by
    intro y
    refine ms_E_open.1 ?_
    have e1 : ∀ᶠ c in ms_E r f y.1, ∀ j ∈ {j | y ∈ F j}, (s j).1 c = (s (α y)).1 c :=
      (eventually_all_finite (hFl.point_finite y)).2 fun j hj =>
        h j (α y) y.1 ⟨hv4 _ (hF3 _ hj), hv4 _ (hF3 _ (hα y))⟩
    have e3 : ∀ᶠ v in 𝓝 y.1, ∃ hv : v ∈ Y', ∀ j, (⟨v, hv⟩ : Y') ∈ F j → y ∈ F j := by
      have := map_nhds_subtype_coe_eq_nhds y.2 (hY.mem_nhds y.2)
      rw [← this, eventually_map]
      filter_upwards [hFl.eventually_subset hF2 y] with y' h'
      exact ⟨y'.2, fun j hj => h' hj⟩
    filter_upwards [e1, ms_E_pi.eventually e3] with c h1 h2
    obtain ⟨hv, h3⟩ := h2
    exact ⟨hv, fun j hj => h1 j (h3 j hj)⟩
  choose T hT1 hT2 hT3 using key
  obtain ⟨t, ht⟩ := ms_glue_fam hI (ι := Y') (fun y => {c | (ms_pi r f c, f c.1) ∈ T y})
    (fun y => s (α y)) (by
      intro y c hc hc'
      have h1 : ContinuousAt (fun c : Space n × ℂ => (ms_pi r f c, f c.1)) c :=
        (ms_pi_cont hA hc'.1).prodMk (hA.cont_f.comp continuous_fst).continuousAt
      filter_upwards [h1.eventually ((hT1 y).mem_nhds hc)] with c' h2 _
      exact h2) (by
      rintro y y' c ⟨h1, h2⟩ hc
      obtain ⟨hy, h3⟩ := hT3 y c hc.1 h1
      obtain ⟨_, h4⟩ := hT3 y' c hc.1 h2
      rw [← h3 _ (hα ⟨_, hy⟩), ← h4 _ (hα ⟨_, hy⟩)])
  refine ⟨t, fun j σ hσ => ?_⟩
  have hσY : σ ∈ Y' := mem_iUnion.2 ⟨j, hσ⟩
  have h1 : ∀ᶠ c in ms_E r f σ, t.1 c = (s (α ⟨σ, hσY⟩)).1 c :=
    ms_E_open.2 ⟨T ⟨σ, hσY⟩, hT1 _, hT2 _, fun c hc hT => ht ⟨σ, hσY⟩ c hT ⟨hc, trivial⟩⟩
  filter_upwards [h1, h (α ⟨σ, hσY⟩) j σ ⟨hv4 _ (hF3 _ (hα ⟨σ, hσY⟩)), hσ⟩] with c h2 h3
  rw [h2, h3]

theorem ms_E_bot {f : Space n → ℂ} (hA : Act r f) {σ : Space n} (hσ : f σ ≠ 1)
    {P : Space n × ℂ → Prop} : ∀ᶠ c in ms_E r f σ, P c := by
  have h1 : ∀ᶠ v in 𝓝 σ, f v ≠ 1 := hA.cont_f.continuousAt.eventually_ne hσ
  filter_upwards [ms_E_pi.eventually h1, ms_E_cov] with c h2 h3
  exact (h2 (ms_pi_one hA h3)).elim

/-- Germs of `I`-sections at the ends of the orbits through `S`. -/
noncomputable def ms_A (I : SheafComplex k (Space n)) (r : ℂ → Space n → Space n) (f : Space n → ℂ)
    (S : Set (Space n)) : Sys S where
  G i := ↥(secOn I (Cov f univ) i)
  d i := {
    toFun := fun t => ⟨fun c => I.d i c.1 (t.1 c), secOn_d I _ i _ t.2⟩
    map_zero' := by ext c; exact map_zero _
    map_add' := by intro s t; ext c; exact map_add _ _ _ }
  dd i t := by ext c; exact I.dd i c.1 _
  bdd := by
    obtain ⟨b, hb⟩ := I.boundedBelow
    exact ⟨b, fun i hi t => by
      ext c
      have := hb i hi c.1
      exact Subsingleton.elim _ _⟩
  N i σ := {
    carrier := {t | ∀ᶠ c in ms_E r f σ.1, t.1 c = 0}
    zero_mem' := by
      change ∀ᶠ c in ms_E r f σ.1, (0 : I.V i c.1) = 0
      exact Eventually.of_forall fun _ => rfl
    add_mem' := by
      intro s t hs ht
      change ∀ᶠ c in ms_E r f σ.1, s.1 c + t.1 c = 0
      filter_upwards [hs, ht] with c h1 h2
      rw [h1, h2, add_zero]
    neg_mem' := by
      intro s hs
      change ∀ᶠ c in ms_E r f σ.1, -s.1 c = 0
      filter_upwards [hs] with c h1
      rw [h1, neg_zero] }
  open_N i t := isOpen_iff_mem_nhds.2 fun σ hσ =>
    (continuous_subtype_val.tendsto σ).eventually (ms_E_ev hσ)
  d_N i σ t ht := by
    change ∀ᶠ c in ms_E r f σ.1, I.d i c.1 (t.1 c) = 0
    filter_upwards [ht] with c h1
    rw [h1, map_zero]

theorem ms_A_flab {f : Space n → ℂ} (hA : Act r f) (hI : FlabbyAlong I Prod.fst (Cover f))
    {O : Set (Space n)} (hO : IsOpen O) : (ms_A I r f (O ∩ {v | f v = 1})).Flab := by
  intro i ι W s hW h
  choose V hV1 hV2 using fun j => isOpen_induced_iff.1 (hW j)
  obtain ⟨t, ht⟩ := ms_end_glue hA hI (fun j => V j ∩ O) (fun j => (hV1 j).inter hO) s (by
    rintro j l σ ⟨⟨h1, h2⟩, h3, -⟩
    by_cases hσ : f σ = 1
    · have h4 := h j l ⟨σ, h2, hσ⟩ ⟨by rw [← hV2]; exact h1, by rw [← hV2]; exact h3⟩
      have h5 : ∀ᶠ c in ms_E r f σ, (s j).1 c - (s l).1 c = 0 := h4
      filter_upwards [h5] with c h6 using sub_eq_zero.1 h6
    · exact ms_E_bot hA hσ)
  refine ⟨t, fun j σ hσ => ?_⟩
  have h1 := ht j σ.1 ⟨by rw [← hV2] at hσ; exact hσ, σ.2.1⟩
  change ∀ᶠ c in ms_E r f σ.1, t.1 c - (s j).1 c = 0
  filter_upwards [h1] with c h2 using sub_eq_zero.2 h2

/-- Germs of `K`-sections on the cover. -/
noncomputable def ms_K (K : SheafComplex k (Space n)) (f : Space n → ℂ) : Sys (Space n × ℂ) where
  G i := ↥(secOn K (Cov f univ) i)
  d i := {
    toFun := fun t => ⟨fun c => K.d i c.1 (t.1 c), secOn_d K _ i _ t.2⟩
    map_zero' := by ext c; exact map_zero _
    map_add' := by intro s t; ext c; exact map_add _ _ _ }
  dd i t := by ext c; exact K.dd i c.1 _
  bdd := by
    obtain ⟨b, hb⟩ := K.boundedBelow
    exact ⟨b, fun i hi t => by
      ext c
      have := hb i hi c.1
      exact Subsingleton.elim _ _⟩
  N i z := {
    carrier := {t | ∀ᶠ c in 𝓝 z, c ∈ Cov f univ → t.1 c = 0}
    zero_mem' := by
      change ∀ᶠ c in 𝓝 z, c ∈ Cov f univ → (0 : K.V i c.1) = 0
      exact Eventually.of_forall fun _ _ => rfl
    add_mem' := by
      intro s t hs ht
      change ∀ᶠ c in 𝓝 z, c ∈ Cov f univ → s.1 c + t.1 c = 0
      filter_upwards [hs, ht] with c h1 h2 hc
      rw [h1 hc, h2 hc, add_zero]
    neg_mem' := by
      intro s hs
      change ∀ᶠ c in 𝓝 z, c ∈ Cov f univ → -s.1 c = 0
      filter_upwards [hs] with c h1 hc
      rw [h1 hc, neg_zero] }
  open_N i t := isOpen_iff_mem_nhds.2 fun z hz => eventually_eventually_nhds.2 hz
  d_N i z t ht := by
    change ∀ᶠ c in 𝓝 z, c ∈ Cov f univ → K.d i c.1 (t.1 c) = 0
    filter_upwards [ht] with c h1 hc
    rw [h1 hc, map_zero]

theorem ms_H (h : Space n → EReal) {S : Set (Space n)} (hh : ContinuousOn h S)
    (hbot : ∀ v ∈ S, ⊥ < h v) : ∃ H : Space n → ℝ, ContinuousOn H S ∧ (∀ v ∈ S, 0 ≤ H v) ∧
      ∀ v ∈ S, ∀ x : ℝ, (x : EReal) < h v ↔ H v < Real.exp (-x) := by
  have hne : ∀ v ∈ S, EReal.exp (-h v) ≠ ⊤ := by
    intro v hv h1
    rw [EReal.exp_eq_top_iff, EReal.neg_eq_top_iff] at h1
    exact (hbot v hv).ne' h1
  refine ⟨fun v => (EReal.exp (-h v)).toReal, ?_, fun v _ => ENNReal.toReal_nonneg, ?_⟩
  · intro v hv
    have hexp : Continuous EReal.exp := EReal.expOrderIso.continuous
    exact (ENNReal.tendsto_toReal (hne v hv)).comp ((hexp.tendsto _).comp
      ((continuous_neg.tendsto _).comp (hh v hv)))
  · intro v hv x
    have h1 : (x : EReal) < h v ↔ EReal.exp (-h v) < EReal.exp (-(x:EReal)) := by
      rw [EReal.exp_lt_exp_iff, EReal.neg_lt_neg_iff]
    rw [h1, ← EReal.coe_neg, EReal.exp_coe, ENNReal.lt_ofReal_iff_toReal_lt (hne v hv)]

noncomputable def ms_w (H : Space n → ℝ) (σ : Space n) (x : Fin 2 → ℝ) : ℂ :=
  ⟨-Real.log (Real.exp (x 0) + H σ), x 1⟩

noncomputable def ms_x (r : ℂ → Space n → Space n) (f : Space n → ℂ) (H : Space n → ℝ)
    (c : Space n × ℂ) : Fin 2 → ℝ :=
  ![Real.log (Real.exp (-c.2.re) - H (ms_pi r f c)), c.2.im]

/-- Coordinates on the part of the cover over `S`. -/
noncomputable def ms_Phi (r : ℂ → Space n → Space n) (H : Space n → ℝ) (S : Set (Space n))
    (z : S × (Fin 2 → ℝ)) : Space n × ℂ :=
  (r (Complex.exp (ms_w H z.1.1 z.2)) z.1.1, ms_w H z.1.1 z.2)

theorem ms_Phi_cov {f : Space n → ℂ} (hA : Act r f) (H : Space n → ℝ) {S : Set (Space n)}
    (hS : S ⊆ {v | f v = 1}) (z : S × (Fin 2 → ℝ)) : ms_Phi r H S z ∈ Cover f := by
  change f (r _ _) = Complex.exp _
  rw [hA.hom, show f z.1.1 = 1 from hS z.1.2, mul_one]
  rfl

theorem ms_Phi_pi {f : Space n → ℂ} (hA : Act r f) (H : Space n → ℝ) {S : Set (Space n)}
    (hS : S ⊆ {v | f v = 1}) (z : S × (Fin 2 → ℝ)) : ms_pi r f (ms_Phi r H S z) = z.1.1 := by
  change r (f (r _ _))⁻¹ (r _ _) = _
  rw [hA.hom, show f z.1.1 = 1 from hS z.1.2, mul_one, hA.act,
    inv_mul_cancel₀ (Complex.exp_ne_zero _), hA.one]

theorem ms_Phi_exp {H : Space n → ℝ} {S : Set (Space n)}
    (h0 : ∀ v ∈ S, 0 ≤ H v) (z : S × (Fin 2 → ℝ)) :
    Real.exp (-(ms_Phi r H S z).2.re) = Real.exp (z.2 0) + H z.1.1 := by
  change Real.exp (-(-Real.log (Real.exp (z.2 0) + H z.1.1))) = _
  rw [neg_neg, Real.exp_log (add_pos_of_pos_of_nonneg (Real.exp_pos _) (h0 _ z.1.2))]

theorem ms_x_Phi {f : Space n → ℂ} (hA : Act r f) {H : Space n → ℝ} {S : Set (Space n)}
    (hS : S ⊆ {v | f v = 1}) (h0 : ∀ v ∈ S, 0 ≤ H v) (z : S × (Fin 2 → ℝ)) :
    ms_x r f H (ms_Phi r H S z) = z.2 := by
  have h1 : ms_x r f H (ms_Phi r H S z) 0 = z.2 0 := by
    change Real.log (Real.exp (-(ms_Phi r H S z).2.re) - H (ms_pi r f (ms_Phi r H S z))) = _
    rw [ms_Phi_exp h0, ms_Phi_pi hA H hS, add_sub_cancel_right, Real.log_exp]
  have h2 : ms_x r f H (ms_Phi r H S z) 1 = z.2 1 := rfl
  funext j
  fin_cases j
  · exact h1
  · exact h2

theorem ms_Phi_x {f : Space n → ℂ} (hA : Act r f) {H : Space n → ℝ} {S : Set (Space n)}
    {c : Space n × ℂ} (hc : c ∈ Cover f) (hcS : ms_pi r f c ∈ S)
    (hlt : H (ms_pi r f c) < Real.exp (-c.2.re)) :
    ms_Phi r H S (⟨_, hcS⟩, ms_x r f H c) = c := by
  have hw : ms_w H (ms_pi r f c) (ms_x r f H c) = c.2 := by
    refine Complex.ext ?_ rfl
    change -Real.log (Real.exp (Real.log (Real.exp (-c.2.re) - H (ms_pi r f c)))
      + H (ms_pi r f c)) = _
    rw [Real.exp_log (sub_pos.2 hlt), sub_add_cancel, Real.log_exp, neg_neg]
  refine Prod.ext ?_ hw
  change r (Complex.exp (ms_w H (ms_pi r f c) (ms_x r f H c))) (r (f c.1)⁻¹ c.1) = c.1
  rw [hw, hA.act, ← (show f c.1 = Complex.exp c.2 from hc), mul_inv_cancel₀ (ms_ne hc), hA.one]

theorem ms_Phi_cont {f : Space n → ℂ} (hA : Act r f) {H : Space n → ℝ} {S : Set (Space n)}
    (hH : ContinuousOn H S) (h0 : ∀ v ∈ S, 0 ≤ H v) : Continuous (ms_Phi r H S) := by
  have h1 : Continuous fun z : S × (Fin 2 → ℝ) => H z.1.1 :=
    (continuousOn_iff_continuous_domRestrict.1 hH).comp continuous_fst
  have h2 : Continuous fun z : S × (Fin 2 → ℝ) => ms_w H z.1.1 z.2 := by
    have h3 : Continuous fun z : S × (Fin 2 → ℝ) => -Real.log (Real.exp (z.2 0) + H z.1.1) := by
      refine (Continuous.log ?_ fun z =>
        (add_pos_of_pos_of_nonneg (Real.exp_pos _) (h0 _ z.1.2)).ne').neg
      exact (Real.continuous_exp.comp ((continuous_apply 0).comp continuous_snd)).add h1
    have h4 : Continuous fun z : S × (Fin 2 → ℝ) => z.2 1 :=
      (continuous_apply 1).comp continuous_snd
    have h5 : (fun z : S × (Fin 2 → ℝ) => ms_w H z.1.1 z.2) = fun z =>
        ((-Real.log (Real.exp (z.2 0) + H z.1.1) : ℝ) : ℂ) + ((z.2 1 : ℝ) : ℂ) * Complex.I :=
      funext fun z => Complex.mk_eq_add_mul_I _ _
    rw [h5]
    exact (Complex.continuous_ofReal.comp h3).add
      ((Complex.continuous_ofReal.comp h4).mul continuous_const)
  exact (hA.cont_r.comp ((Complex.continuous_exp.comp h2).prodMk
    (continuous_subtype_val.comp continuous_fst))).prodMk h2

theorem ms_inv {f : Space n → ℂ} (hA : Act r f) {O : Set (Space n)} (hO : IsOpen O)
    {H : Space n → ℝ} (hH : ContinuousOn H (O ∩ {v | f v = 1})) {c : Space n × ℂ}
    (hc : c ∈ Cov f univ) (hcS : ms_pi r f c ∈ O ∩ {v | f v = 1})
    (hlt : H (ms_pi r f c) < Real.exp (-c.2.re)) :
    Tendsto (fun c' => (ms_pi r f c', ms_x r f H c')) (𝓝[Cov f univ] c)
      (𝓝 (ms_pi r f c, ms_x r f H c)) ∧
    ∀ᶠ c' in 𝓝[Cov f univ] c, ms_pi r f c' ∈ O ∩ {v | f v = 1} ∧
      H (ms_pi r f c') < Real.exp (-c'.2.re) := by
  have h1 : Tendsto (ms_pi r f) (𝓝[Cov f univ] c) (𝓝 (ms_pi r f c)) :=
    (ms_pi_cont hA hc.1).mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ c' in 𝓝[Cov f univ] c, ms_pi r f c' ∈ O ∩ {v | f v = 1} := by
    filter_upwards [h1.eventually (hO.mem_nhds hcS.1), self_mem_nhdsWithin] with c' h3 h4
    exact ⟨h3, ms_pi_one hA h4.1⟩
  have h3 : Tendsto (fun c' => H (ms_pi r f c')) (𝓝[Cov f univ] c) (𝓝 (H (ms_pi r f c))) :=
    (hH _ hcS).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, h2⟩)
  have h4 : Tendsto (fun c' : Space n × ℂ => Real.exp (-c'.2.re)) (𝓝[Cov f univ] c)
      (𝓝 (Real.exp (-c.2.re))) :=
    ((Real.continuous_exp.comp (Complex.continuous_re.comp continuous_snd).neg).tendsto c).mono_left
      nhdsWithin_le_nhds
  refine ⟨h1.prodMk_nhds (tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)), ?_⟩
  · exact (h4.sub h3).log (sub_pos.2 hlt).ne'
  · exact ((Complex.continuous_im.comp continuous_snd).tendsto c).mono_left nhdsWithin_le_nhds
  · filter_upwards [h2, h3.eventually_lt h4 hlt] with c' h5 h6 using ⟨h5, h6⟩

theorem ms_D_flab {f : Space n → ℂ} (hA : Act r f) (hK : FlabbyAlong K Prod.fst (Cover f))
    {O : Set (Space n)} (hO : IsOpen O) {H : Space n → ℝ}
    (hH : ContinuousOn H (O ∩ {v | f v = 1})) (h0 : ∀ v ∈ O ∩ {v | f v = 1}, 0 ≤ H v) :
    ((ms_K K f).pull (ms_Phi r H (O ∩ {v | f v = 1})) (ms_Phi_cont hA hH h0)).Flab := by
  intro i ι W s hW h
  have hS : (O ∩ {v | f v = 1}) ⊆ {v | f v = 1} := inter_subset_right
  let W' : ι → Set (Space n × ℂ) := fun j => {c | ∃ hc : ms_pi r f c ∈ O ∩ {v | f v = 1},
    H (ms_pi r f c) < Real.exp (-c.2.re) ∧
      ((⟨_, hc⟩ : ↥(O ∩ {v | f v = 1})), ms_x r f H c) ∈ W j}
  have hW' : ∀ j, ∀ c ∈ W' j, c ∈ Cov f univ → ∀ᶠ c' in 𝓝 c, c' ∈ Cov f univ → c' ∈ W' j := by
    rintro j c ⟨hc, hlt, hcW⟩ hcC
    obtain ⟨h1, h2⟩ := ms_inv hA hO hH hcC hc hlt
    have h3 := (hW j).mem_nhds hcW
    rw [(Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id).nhds_eq_comap,
      mem_comap] at h3
    obtain ⟨T, hT, hTW⟩ := h3
    rw [← eventually_nhdsWithin_iff]
    filter_upwards [h1.eventually hT, h2] with c' h5 h6
    exact ⟨h6.1, h6.2, hTW h5⟩
  obtain ⟨t, ht⟩ := ms_glue_fam hK W' s hW' (by
    rintro j l c ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ hc
    have h7 : ∀ᶠ c' in 𝓝 (ms_Phi r H (O ∩ {v | f v = 1}) (⟨_, h1⟩, ms_x r f H c)),
      c' ∈ Cov f univ → (s j).1 c' - (s l).1 c' = 0 := h j l _ ⟨h3, h6⟩
    rw [ms_Phi_x hA hc.1 h1 h2] at h7
    exact sub_eq_zero.1 (h7.self_of_nhds hc))
  refine ⟨t, fun j z hz => ?_⟩
  change ∀ᶠ c in 𝓝 (ms_Phi r H (O ∩ {v | f v = 1}) z), c ∈ Cov f univ → t.1 c - (s j).1 c = 0
  have h1 : ms_Phi r H (O ∩ {v | f v = 1}) z ∈ W' j := by
    have h2 := ms_Phi_pi hA H hS z
    refine ⟨by rw [h2]; exact z.1.2, ?_, ?_⟩
    · rw [ms_Phi_exp h0, h2]
      exact lt_add_of_pos_left _ (Real.exp_pos _)
    · have h3 : ((⟨ms_pi r f (ms_Phi r H (O ∩ {v | f v = 1}) z), by rw [h2]; exact z.1.2⟩ :
          ↥(O ∩ {v | f v = 1})), ms_x r f H (ms_Phi r H (O ∩ {v | f v = 1}) z)) = z :=
        Prod.ext (Subtype.ext h2) (ms_x_Phi hA hS h0 z)
      rw [h3]; exact hz
  have hc : ms_Phi r H (O ∩ {v | f v = 1}) z ∈ Cov f univ := ⟨ms_Phi_cov hA H hS z, trivial⟩
  filter_upwards [hW' j _ h1 hc] with c h2 h3
  exact sub_eq_zero.2 (ht j c (h2 h3) h3)

/-- The comparison map on sections over the whole cover. -/
noncomputable def ms_T (M : Specialization r I J K) {f : Space n → ℂ} (hA : Act r f) (i : ℤ) :
    ↥(secOn I (Cov f univ) i) →+ ↥(secOn K (Cov f univ) i) where
  toFun s := ⟨Transfer M (LiftLog f) i s.1, (transfer_on M (ms_base hA) i s.1 s.2).1⟩
  map_zero' := Subtype.ext (map_zero (Transfer M (LiftLog f) i))
  map_add' s t := Subtype.ext (map_add (Transfer M (LiftLog f) i) s.1 t.1)

theorem ms_fam (M : Specialization r I J K) {f : Space n → ℂ} (hA : Act r f)
    (hI : FlabbyAlong I Prod.fst (Cover f)) (hK : FlabbyAlong K Prod.fst (Cover f))
    {O : Set (Space n)} {H : Space n → ℝ}
    (hH : ContinuousOn H (O ∩ {v | f v = 1})) (h0 : ∀ v ∈ O ∩ {v | f v = 1}, 0 ≤ H v) :
    Sys.Fam (ms_A I r f (O ∩ {v | f v = 1}))
      ((ms_K K f).pull (ms_Phi r H (O ∩ {v | f v = 1})) (ms_Phi_cont hA hH h0)) univ
      (ms_T M hA) := by
  have hS : (O ∩ {v | f v = 1}) ⊆ {v | f v = 1} := inter_subset_right
  have hc : ∀ p, ms_Phi r H (O ∩ {v | f v = 1}) p ∈ Cov f univ :=
    fun p => ⟨ms_Phi_cov hA H hS p, trivial⟩
  have hp : ∀ p, ms_pi r f (ms_Phi r H (O ∩ {v | f v = 1}) p) = p.1.1 := ms_Phi_pi hA H hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i s p _
    change ∀ᶠ c in 𝓝 (ms_Phi r H (O ∩ {v | f v = 1}) p), c ∈ Cov f univ →
      K.d i c.1 (Transfer M (LiftLog f) i s.1 c) -
        Transfer M (LiftLog f) (i+1) (fun c => I.d i c.1 (s.1 c)) c = 0
    exact Eventually.of_forall fun c hc =>
      sub_eq_zero.2 ((transfer_on M (ms_base hA) i s.1 s.2).2 c hc)
  · intro i s p _ hs
    change ∀ᶠ c in 𝓝 (ms_Phi r H (O ∩ {v | f v = 1}) p), c ∈ Cov f univ →
      Transfer M (LiftLog f) i s.1 c = 0
    have h1 := ms_S_near M hA s (σ := p.1.1) hs
    have h2 : Tendsto (ms_pi r f) (𝓝 (ms_Phi r H (O ∩ {v | f v = 1}) p)) (𝓝 p.1.1) := by
      have := (ms_pi_cont hA (hc p).1).tendsto
      rwa [hp] at this
    filter_upwards [h2.eventually h1] with c h3 hcC using h3 c hcC rfl
  · intro i p _ t ht
    have ht' : ∀ᶠ c in 𝓝 (ms_Phi r H (O ∩ {v | f v = 1}) p), c ∈ Cov f univ →
      K.d (i+1) c.1 (t.1 c) = 0 := ht
    obtain ⟨s, hs, hs2, τ, hτ⟩ := stalk_surj M hA.cont_r hA.cont_f hA.hom hI hA.act hA.one
      (hc p).1 i (t.1 _) (ht'.self_of_nhds (hc p))
    have hs3 := (ms_end_iff hA (hc p).1 (P := fun c => I.d (i+1) c.1 (s c) = 0)).1 hs2
    rw [hp] at hs3
    have hs4 : On I Prod.fst (Cov f univ) (i+1) s := by rw [ms_cov]; exact hs
    obtain ⟨u, hu⟩ := ms_ext hK (i := i) (hc p) τ
    let t1 : ↥(secOn K (Cov f univ) (i+1)) := t
    let u1 : ↥(secOn K (Cov f univ) (i+1)) := (ms_K K f).d i u
    refine ⟨⟨s, hs4⟩, hs3, u, ?_⟩
    refine ms_germ (t1 - ms_T M hA (i+1) ⟨s, hs4⟩ - u1) (hc p) ?_
    change t.1 _ - Transfer M (LiftLog f) (i+1) s _ - K.d i _ (u.1 _) = 0
    rw [hu, hτ, sub_self]
  · intro i p _ s hs hb
    obtain ⟨u, hu⟩ := hb
    have hu' : ∀ᶠ c in 𝓝 (ms_Phi r H (O ∩ {v | f v = 1}) p), c ∈ Cov f univ →
      Transfer M (LiftLog f) (i+1) s.1 c - K.d i c.1 (u.1 c) = 0 := hu
    have hs' : ∀ᶠ c in ms_E r f p.1.1, I.d (i+1) c.1 (s.1 c) = 0 := hs
    have hs2 : On I Prod.fst (Cover f) (i+1) s.1 := by rw [← ms_cov]; exact s.2
    obtain ⟨σ, hσ, h1⟩ := stalk_inj M hA.cont_r hA.cont_f hA.hom hI hA.act hA.one (hc p).1 i s.1 hs2
      ((ms_end_iff hA (hc p).1 (P := fun c => I.d (i+1) c.1 (s.1 c) = 0)).2
        (by rw [hp]; exact hs')) (u.1 _) (sub_eq_zero.1 (hu'.self_of_nhds (hc p)))
    have h2 := (ms_end_iff hA (hc p).1 (P := fun c => s.1 c = I.d i c.1 (σ c))).1 h1
    rw [hp] at h2
    have hσ' : On I Prod.fst (Cov f univ) i σ := by rw [ms_cov]; exact hσ
    refine ⟨⟨σ, hσ'⟩, ?_⟩
    change ∀ᶠ c in ms_E r f p.1.1, s.1 c - I.d i c.1 (σ c) = 0
    filter_upwards [h2] with c h3 using sub_eq_zero.2 h3

theorem ms_exact (M : Specialization r I J K) {f : Space n → ℂ} (hA : Act r f)
    (hI : FlabbyAlong I Prod.fst (Cover f)) (hK : FlabbyAlong K Prod.fst (Cover f))
    {O : Set (Space n)} (hO : IsOpen O) {H : Space n → ℝ}
    (hH : ContinuousOn H (O ∩ {v | f v = 1})) (h0 : ∀ v ∈ O ∩ {v | f v = 1}, 0 ≤ H v)
    (i : ℤ) (s : ↥(secOn I (Cov f univ) (i+1+1))) (t : ↥(secOn K (Cov f univ) (i+1)))
    (hs : ∀ σ ∈ O ∩ {v | f v = 1}, ∀ᶠ c in ms_E r f σ, I.d (i+1+1) c.1 (s.1 c) = 0)
    (ht : ∀ c ∈ Cov f univ, ms_pi r f c ∈ O → H (ms_pi r f c) < Real.exp (-c.2.re) →
      Transfer M (LiftLog f) (i+1+1) s.1 c = K.d (i+1) c.1 (t.1 c)) :
    ∃ (s' : ↥(secOn I (Cov f univ) (i+1))) (t' : ↥(secOn K (Cov f univ) i)),
      (∀ σ ∈ O ∩ {v | f v = 1}, ∀ᶠ c in ms_E r f σ, s.1 c = I.d (i+1) c.1 (s'.1 c)) ∧
      ∀ c ∈ Cov f univ, ms_pi r f c ∈ O → H (ms_pi r f c) < Real.exp (-c.2.re) →
        t.1 c - Transfer M (LiftLog f) (i+1) s'.1 c = K.d i c.1 (t'.1 c) := by
  have hS : (O ∩ {v | f v = 1}) ⊆ {v | f v = 1} := inter_subset_right
  have hlc : LocallyCompactSpace ↥(O ∩ {v | f v = 1}) :=
    (hO.isLocallyClosed.inter
      (isClosed_eq hA.cont_f continuous_const).isLocallyClosed).locallyCompactSpace
  let C : CompactExhaustion ↥(O ∩ {v | f v = 1}) := CompactExhaustion.choice _
  have hnn : ∀ m : ℕ, (0:ℝ) ≤ m := fun m => Nat.cast_nonneg m
  obtain ⟨s', t', h1, h2⟩ := (ms_fam M hA hI hK hH h0).exact (ms_A_flab hA hI hO)
    (ms_D_flab hA hK hO hH h0)
    (Z := fun m => C m ×ˢ Metric.closedBall (0 : Fin 2 → ℝ) m)
    (fun m => (C.isCompact m).prod (isCompact_closedBall _ _))
    (fun m => by
      rw [interior_prod_eq]
      refine prod_mono (C.subset_interior_succ m) ?_
      refine Subset.trans ?_ Metric.ball_subset_interior_closedBall
      exact Metric.closedBall_subset_ball (by push_cast; linarith))
    (by
      refine eq_univ_of_forall fun p => ?_
      obtain ⟨m1, hm1⟩ := C.exists_mem p.1
      obtain ⟨m2, hm2⟩ := exists_nat_ge ‖p.2‖
      refine mem_iUnion.2 ⟨max m1 m2, C.subset (le_max_left _ _) hm1, ?_⟩
      rw [mem_closedBall_zero_iff]
      exact hm2.trans (by exact_mod_cast le_max_right m1 m2))
    (fun m y => by
      by_cases hy : y ∈ C m
      · refine ⟨fun _ => -(m:ℝ), fun _ => (m:ℝ), ?_⟩
        ext u
        simp only [mem_ofPred_eq, mem_prod, hy, true_and, mem_closedBall_zero_iff,
          pi_norm_le_iff_of_nonneg (hnn m), Real.norm_eq_abs, abs_le, mem_Icc, Pi.le_def,
          forall_and]
      · refine ⟨fun _ => 1, fun _ => 0, ?_⟩
        rw [Icc_eq_empty (fun h => by have := h 0; norm_num at this)]
        ext u
        simp [hy])
    i s t (fun p _ => hs p.1.1 p.1.2) (fun p _ => by
      change ∀ᶠ c in 𝓝 (ms_Phi r H (O ∩ {v | f v = 1}) p), c ∈ Cov f univ →
        Transfer M (LiftLog f) (i+1+1) s.1 c - K.d (i+1) c.1 (t.1 c) = 0
      have h3 := ms_Phi_pi hA H hS p
      have h4 := (ms_inv hA hO hH (c := ms_Phi r H (O ∩ {v | f v = 1}) p)
        ⟨ms_Phi_cov hA H hS p, trivial⟩ (by rw [h3]; exact p.1.2) (by
          rw [ms_Phi_exp h0, h3]; exact lt_add_of_pos_left _ (Real.exp_pos _))).2
      filter_upwards [eventually_nhdsWithin_iff.1 h4] with c h5 h6
      exact sub_eq_zero.2 (ht c h6 (h5 h6).1.1 (h5 h6).2))
  refine ⟨s', t', fun σ hσ => ?_, fun c hc hcO hlt => ?_⟩
  · have h3 : ∀ᶠ c in ms_E r f σ, s.1 c - I.d (i+1) c.1 (s'.1 c) = 0 :=
      h1 (⟨σ, hσ⟩, 0) trivial
    filter_upwards [h3] with c h4 using sub_eq_zero.1 h4
  · have hcS : ms_pi r f c ∈ O ∩ {v | f v = 1} := ⟨hcO, ms_pi_one hA hc.1⟩
    have h3 : ∀ᶠ c' in 𝓝 (ms_Phi r H (O ∩ {v | f v = 1}) (⟨_, hcS⟩, ms_x r f H c)),
        c' ∈ Cov f univ → t.1 c' - Transfer M (LiftLog f) (i+1) s'.1 c' - K.d i c'.1 (t'.1 c') = 0 :=
      h2 (⟨_, hcS⟩, ms_x r f H c) trivial
    rw [ms_Phi_x hA hc.1 hcS hlt] at h3
    exact sub_eq_zero.1 (h3.self_of_nhds hc)

/-- `Wh` in the coordinates of the cover, and extension of its sections. -/
theorem ms_Wh {f : Space n → ℂ} (hA : Act r f) {O : Set (Space n)} (hO : IsOpen O)
    {h : Space n → EReal} {H : Space n → ℝ} (hH : ContinuousOn H (O ∩ {v | f v = 1}))
    (hHh : ∀ v ∈ O ∩ {v | f v = 1}, ∀ x : ℝ, (x : EReal) < h v ↔ H v < Real.exp (-x)) :
    (∀ c, c ∈ Wh r f (O ∩ {v | f v = 1}) h ↔
      c ∈ Cov f univ ∧ ms_pi r f c ∈ O ∧ H (ms_pi r f c) < Real.exp (-c.2.re)) ∧
    ∀ c ∈ Wh r f (O ∩ {v | f v = 1}) h, ∀ᶠ c' in 𝓝 c, c' ∈ Cov f univ →
      c' ∈ Wh r f (O ∩ {v | f v = 1}) h := by
  have h1 : ∀ c, c ∈ Wh r f (O ∩ {v | f v = 1}) h ↔
      c ∈ Cov f univ ∧ ms_pi r f c ∈ O ∧ H (ms_pi r f c) < Real.exp (-c.2.re) := by
    intro c
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, trivial⟩, h2.1, (hHh _ h2 _).1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : ms_pi r f c ∈ O ∩ {v | f v = 1} := ⟨h2, ms_pi_one hA h1.1⟩
      exact ⟨h1.1, h4, (hHh _ h4 _).2 h3⟩
  refine ⟨h1, fun c hc => ?_⟩
  obtain ⟨h2, h3, h4⟩ := (h1 c).1 hc
  have h5 := (ms_inv hA hO hH h2 ⟨h3, ms_pi_one hA h2.1⟩ h4).2
  filter_upwards [eventually_nhdsWithin_iff.1 h5] with c' h6 h7
  exact (h1 c').2 ⟨h7, (h6 h7).1.1, (h6 h7).2⟩

theorem ms_end_one {f : Space n → ℂ} (hA : Act r f) {σ : Space n} (hσ : f σ = 1)
    {P : Space n × ℂ → Prop} :
    (∀ᶠ p in comap b (𝓝 (σ, 0)), P (a r p, LiftLog f (σ, 0) p)) ↔ ∀ᶠ c in ms_E r f σ, P c := by
  have hc : ((σ, 0) : Space n × ℂ) ∈ Cover f := by
    change f σ = Complex.exp 0
    rw [hσ, Complex.exp_zero]
  have h1 : ms_pi r f ((σ, 0) : Space n × ℂ) = σ := by
    change r (f σ)⁻¹ σ = σ
    rw [hσ, inv_one, hA.one]
  have h2 := ms_end_iff hA hc (P := P)
  rw [h1] at h2
  exact h2

/-- The hypothesis `hbot` is needed: over points with `h = ⊥` the set `Wh` is empty and a class on
the rest of `O` need not extend. -/
theorem master_surj (M : Specialization r I J K) {f : Space n → ℂ} (hA : Act r f)
    (hI : FlabbyAlong I Prod.fst (Cover f)) (hK : FlabbyAlong K Prod.fst (Cover f))
    (O : Set (Space n)) (hO : IsOpen O) (h : Space n → EReal) (hh : ContinuousOn h (O ∩ {v | f v = 1}))
    (hbot : ∀ v ∈ O ∩ {v | f v = 1}, ⊥ < h v)
    (i : ℤ) (t : ∀ c : Space n × ℂ, K.V (i+1) c.1)
    (ht : On K Prod.fst (Wh r f (O ∩ {v | f v = 1}) h) (i+1) t)
    (hcl : ∀ c ∈ Wh r f (O ∩ {v | f v = 1}) h, K.d (i+1) c.1 (t c) = 0) :
    ∃ s, On I Prod.fst (Cover f) (i+1) s ∧ ClosedEnd I r f (O ∩ {v | f v = 1}) (i+1) s ∧
      ∃ τ, On K Prod.fst (Wh r f (O ∩ {v | f v = 1}) h) i τ ∧
        ∀ c ∈ Wh r f (O ∩ {v | f v = 1}) h,
          t c - Transfer M (LiftLog f) (i+1) s c = K.d i c.1 (τ c) := by
  obtain ⟨H, hH1, hH2, hH3⟩ := ms_H h hh hbot
  obtain ⟨hW, hWo⟩ := ms_Wh hA hO hH1 hH3
  have hWc : Wh r f (O ∩ {v | f v = 1}) h ⊆ Cov f univ := fun c hc => ((hW c).1 hc).1
  obtain ⟨t', ht'⟩ := ms_extend hK hWc hWo t ht
  obtain ⟨s', τ', h1, h2⟩ := ms_exact M hA hI hK hO hH1 hH2 i 0 t'
    (fun σ _ => Eventually.of_forall fun c => map_zero _) (fun c hc hcO hlt => by
      have hcW := (hW c).2 ⟨hc, hcO, hlt⟩
      rw [ht' c hcW, hcl c hcW]
      exact congrFun (map_zero (Transfer M (LiftLog f) (i+1+1))) c)
  refine ⟨s'.1, by rw [← ms_cov]; exact s'.2, fun σ hσ => ?_, τ'.1, fun c hc => ?_, fun c hc => ?_⟩
  · refine (ms_end_one hA hσ.2 (P := fun c => I.d (i+1) c.1 (s'.1 c) = 0)).2 ?_
    filter_upwards [h1 σ hσ] with c h3 using h3.symm
  · obtain ⟨u, hu, h3⟩ := τ'.2 c (hWc hc)
    exact ⟨u, hu, h3.filter_mono (nhdsWithin_mono _ hWc)⟩
  · obtain ⟨h3, h4, h5⟩ := (hW c).1 hc
    rw [← ht' c hc]
    exact h2 c h3 h4 h5

theorem master_inj (M : Specialization r I J K) {f : Space n → ℂ} (hA : Act r f)
    (hI : FlabbyAlong I Prod.fst (Cover f)) (hK : FlabbyAlong K Prod.fst (Cover f))
    (O : Set (Space n)) (hO : IsOpen O) (h : Space n → EReal) (hh : ContinuousOn h (O ∩ {v | f v = 1}))
    (hbot : ∀ v ∈ O ∩ {v | f v = 1}, ⊥ < h v)
    (i : ℤ) (s : ∀ c : Space n × ℂ, I.V (i+1) c.1) (hs : On I Prod.fst (Cover f) (i+1) s)
    (hcl : ClosedEnd I r f (O ∩ {v | f v = 1}) (i+1) s)
    (τ : ∀ c : Space n × ℂ, K.V i c.1) (hτ : On K Prod.fst (Wh r f (O ∩ {v | f v = 1}) h) i τ)
    (hst : ∀ c ∈ Wh r f (O ∩ {v | f v = 1}) h,
      Transfer M (LiftLog f) (i+1) s c = K.d i c.1 (τ c)) :
    ∃ σ, On I Prod.fst (Cover f) i σ ∧ ∀ v ∈ O ∩ {v | f v = 1},
      ∀ᶠ p in comap b (𝓝 (v, 0)),
        s (a r p, LiftLog f (v, 0) p) = I.d i _ (σ (a r p, LiftLog f (v, 0) p)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
  obtain ⟨H, hH1, hH2, hH3⟩ := ms_H h hh hbot
  obtain ⟨hW, hWo⟩ := ms_Wh hA hO hH1 hH3
  have hWc : Wh r f (O ∩ {v | f v = 1}) h ⊆ Cov f univ := fun c hc => ((hW c).1 hc).1
  obtain ⟨τ', hτ'⟩ := ms_extend hK hWc hWo τ hτ
  have hs' : On I Prod.fst (Cov f univ) (j+1+1) s := by rw [ms_cov]; exact hs
  obtain ⟨s', _, h1, _⟩ := ms_exact M hA hI hK hO hH1 hH2 j ⟨s, hs'⟩ τ'
    (fun σ hσ => (ms_end_one hA hσ.2 (P := fun c => I.d (j+1+1) c.1 (s c) = 0)).1 (hcl σ hσ))
    (fun c hc hcO hlt => by
      have hcW := (hW c).2 ⟨hc, hcO, hlt⟩
      rw [hτ' c hcW]
      exact hst c hcW)
  refine ⟨s'.1, by rw [← ms_cov]; exact s'.2, fun v hv => ?_⟩
  exact (ms_end_one hA hv.2 (P := fun c => s c = I.d (j+1) c.1 (s'.1 c))).2 (h1 v hv)

/-- `q : Y → Space n` identifies the open set `Y` with the complement of the exceptional divisor in
the chart `j` of the blow-up (or with the whole chart), compatibly with scaling and with `ℓ`. -/
structure Chart (r : ℂ → Space n → Space n) (f : Space n → ℂ) (j : Fin n)
    (ℓ : Space n →ₗ[ℂ] ℂ) (Y : Set (Space n)) (q : Space n → Space n) : Prop where
  base : Base r f Y q (fun v => scaleNormal j 0 (q v))
  inj : InjOn q Y
  opn : ∀ v ∈ Y, 𝓝 (q v) ≤ map q (𝓝 v)
  img : ∀ x : Space n, x j ≠ 0 → ∃ v ∈ Y, q v = x
  equi : ∀ t, t ≠ 0 → ∀ v ∈ Y, q (r t v) = scaleNormal j t (q v)
  func : ∀ v ∈ Y, f v = ℓ (blow j (q v))

theorem tw_on_mono {I : SheafComplex k (Space n)} {A A' : Set (Space n × ℂ)} (h : A' ⊆ A) {i : ℤ}
    {s : ∀ c : Space n × ℂ, I.V i c.1} (hs : On I Prod.fst A i s) : On I Prod.fst A' i s := by
  intro y hy
  obtain ⟨t, ht, h1⟩ := hs y (h hy)
  exact ⟨t, ht, h1.filter_mono (nhdsWithin_mono _ h)⟩

theorem tw_blow (j : Fin n) (ℓ : Space n →ₗ[ℂ] ℂ) (y : Space n) :
    ℓ (blow j y) = y j * ℓ (direction j y) := by
  simp [blow, map_smul, smul_eq_mul]

theorem tw_dir (j : Fin n) (t : ℂ) (y : Space n) :
    direction j (scaleNormal j t y) = direction j y := by
  simp [direction, scaleNormal]

theorem tw_scale0 (j : Fin n) (t : ℂ) (y : Space n) :
    scaleNormal j 0 (scaleNormal j t y) = scaleNormal j 0 y := by
  simp [scaleNormal]

/-- Orbit representative of a point of the divisor off the strict transform; statements about the
end of this orbit are statements near the point. -/
theorem tw_end_nhds {f : Space n → ℂ} (hA : Act r f)
    {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)} {q : Space n → Space n}
    (C : Chart r f j ℓ Y q) {y : Space n} (hyj : y j = 0) (hy : ℓ (direction j y) ≠ 0) :
    ∃ σ ∈ Y, f σ = 1 ∧ scaleNormal j 0 (q σ) = y ∧
      ∀ P : Space n × ℂ → Prop,
        (∀ᶠ p in comap b (𝓝 (σ, 0)), P (a r p, LiftLog f (σ, 0) p)) →
        ∃ W, IsOpen W ∧ y ∈ W ∧ ∀ c ∈ Cov f Y, q c.1 ∈ W → P c := by
  obtain ⟨g, hg⟩ : ∃ g : Space n → ℂ, ∀ v, g v = ℓ (direction j v) := ⟨_, fun _ => rfl⟩
  have hgc : Continuous g := by
    have h1 : Continuous ℓ := ℓ.continuous_of_finiteDimensional
    have h2 : Continuous fun v : Space n => direction j v :=
      continuous_id.update j continuous_const
    have h3 : g = fun v => ℓ (direction j v) := funext hg
    rw [h3]
    exact h1.comp h2
  rw [← hg] at hy
  obtain ⟨σ, hσY, hσ⟩ := C.img (Function.update y j (g y)⁻¹) (by simpa using hy)
  have hfσ : f σ = 1 := by
    have h1 : direction j (Function.update y j (g y)⁻¹) = direction j y := by simp [direction]
    rw [C.func σ hσY, hσ, tw_blow, h1, ← hg, Function.update_self]
    exact inv_mul_cancel₀ hy
  refine ⟨σ, hσY, hfσ, ?_, ?_⟩
  · rw [hσ]
    unfold scaleNormal
    rw [zero_mul, Function.update_idem, ← hyj]
    exact Function.update_eq_self _ _
  · intro P hP
    rw [Filter.eventually_comap, nhds_prod_eq, Filter.eventually_prod_iff] at hP
    obtain ⟨pa, ha, pb, hb, hab⟩ := hP
    have hN : ∀ᶠ z in 𝓝 (q σ), ∃ v, v ∈ Y ∧ pa v ∧ q v = z := by
      have := C.opn σ hσY (image_mem_map (inter_mem (C.base.open_Y.mem_nhds hσY) ha))
      filter_upwards [this] with z hz
      obtain ⟨v, ⟨h1, h2⟩, h3⟩ := hz
      exact ⟨v, h1, h2, h3⟩
    rw [hσ] at hN
    have hc1 : Tendsto (fun v : Space n => Function.update v j (g v)⁻¹) (𝓝 y)
        (𝓝 (Function.update y j (g y)⁻¹)) :=
      continuousAt_id.update j (hgc.continuousAt.inv₀ hy)
    have hc2 : Tendsto (fun v : Space n => v j * g v) (𝓝 y) (𝓝 0) := by
      have h1 : Continuous fun v : Space n => v j * g v := (continuous_apply j).mul hgc
      have h2 := h1.tendsto y
      simpa [hyj] using h2
    obtain ⟨W, hW1, hW2, hW3⟩ := eventually_nhds_iff.1 ((hc1.eventually hN).and (hc2.eventually hb))
    refine ⟨W, hW2, hW3, ?_⟩
    rintro ⟨v, w⟩ ⟨hcf, hvY⟩ hqW
    obtain ⟨⟨v', hv'Y, hpa, hqv'⟩, hpb⟩ := hW1 _ hqW
    have hcf' : f v = Complex.exp w := hcf
    have hvY' : v ∈ Y := hvY
    have hfv : f v = (q v) j * g (q v) := by rw [C.func v hvY', tw_blow, hg]
    have hne : Complex.exp (-w) ≠ 0 := Complex.exp_ne_zero _
    have hv'' : v' = r (Complex.exp (-w)) v := by
      apply C.inj hv'Y (C.base.inv_Y _ hne v hvY')
      rw [hqv', C.equi _ hne v hvY']
      unfold scaleNormal
      have h1 : q v j * g (q v) ≠ 0 := by
        rw [← hfv, hcf']; exact Complex.exp_ne_zero _
      have h2 := left_ne_zero_of_mul h1
      have h3 := right_ne_zero_of_mul h1
      have h4 : (g (q v))⁻¹ = Complex.exp (-w) * q v j := by
        rw [Complex.exp_neg, ← hcf', hfv]
        field_simp
      exact congrArg (Function.update (q v) j) h4
    have hfv' : f v' = 1 := by
      rw [hv'', C.base.hom, hcf', ← Complex.exp_add]; simp
    have key := hab hpa (y := Complex.exp w) (by rw [← hcf', hfv]; exact hpb) (v', w) rfl
    have e1 : a r (v', w) = v := by
      change r (Complex.exp w) v' = v
      rw [hv'', hA.act, ← Complex.exp_add]; simp [hA.one]
    have e2 : LiftLog f (σ, 0) (v', w) = w := by
      unfold LiftLog; simp [hfσ, hfv']
    rw [e1, e2] at key
    exact key

/-- The points of `Y` whose orbit ends in `W`. -/
def tw_O (f : Space n → ℂ) (j : Fin n) (Y : Set (Space n)) (q : Space n → Space n)
    (W : Set (Space n)) : Set (Space n) :=
  {v | v ∈ Y ∧ f v ≠ 0 ∧ scaleNormal j 0 (q v) ∈ W}

theorem tw_O_open {f : Space n → ℂ} {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)}
    {q : Space n → Space n} (C : Chart r f j ℓ Y q) {W : Set (Space n)} (hW : IsOpen W) :
    IsOpen (tw_O f j Y q W) := by
  rw [isOpen_iff_mem_nhds]
  rintro v ⟨h1, h2, h3⟩
  filter_upwards [C.base.open_Y.mem_nhds h1, C.base.cont_f.continuousAt.eventually_ne h2,
    (C.base.cont_q' v h1 h2).eventually (hW.mem_nhds h3)] with z a1 a2 a3
  exact ⟨a1, a2, a3⟩

theorem tw_end_of_nhds {f : Space n → ℂ} {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)}
    {q : Space n → Space n} (C : Chart r f j ℓ Y q) {W : Set (Space n)} (hW : IsOpen W)
    (P : Space n × ℂ → Prop) (h : ∀ c ∈ Cov f Y, q c.1 ∈ W → P c) :
    ∀ σ ∈ tw_O f j Y q W ∩ {v | f v = 1},
      ∀ᶠ p in comap b (𝓝 (σ, 0)), P (a r p, LiftLog f (σ, 0) p) := by
  rintro σ ⟨⟨h1, h2, h3⟩, h4⟩
  have h5 := (C.base.lim σ h1 h2).eventually (hW.mem_nhds h3)
  have h6 : ∀ᶠ p in comap b (𝓝 (σ, (0:ℂ))), p.1 ∈ Y ∧ f p.1 ≠ 0 := by
    have h7 : ∀ᶠ z in 𝓝 (σ, (0:ℂ)), z.1 ∈ Y ∧ f z.1 ≠ 0 :=
      (continuousAt_fst.eventually (C.base.open_Y.mem_nhds h1)).and
        (continuousAt_fst.eventually (C.base.cont_f.continuousAt.eventually_ne h2))
    exact tendsto_comap.eventually h7
  filter_upwards [h5, h6] with p h7 h8
  refine h _ ⟨?_, C.base.inv_Y _ (Complex.exp_ne_zero _) _ h8.1⟩ h7
  have h4' : f σ = 1 := h4
  change f (r (Complex.exp p.2) p.1) = Complex.exp (0 + Complex.log (f p.1 / f σ) + p.2)
  rw [C.base.hom, h4', zero_add, div_one, Complex.exp_add, Complex.exp_log h8.2, mul_comm]

/-- `S s` vanishes at the points whose orbit ends where `s` vanishes. -/
theorem tw_transfer_zero (M : Specialization r I J K) {f : Space n → ℂ} (hA : Act r f)
    {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)} {q : Space n → Space n}
    (C : Chart r f j ℓ Y q) {W : Set (Space n)} {i : ℤ} {s : ∀ c : Space n × ℂ, I.V i c.1}
    (hs : On I Prod.fst (Cov f Y) i s)
    (h : ∀ v ∈ tw_O f j Y q W ∩ {v | f v = 1},
      ∀ᶠ p in comap b (𝓝 (v, 0)), s (a r p, LiftLog f (v, 0) p) = 0) :
    ∀ c ∈ Cov f Y, scaleNormal j 0 (q c.1) ∈ W → Transfer M (LiftLog f) i s c = 0 := by
  intro c hc hcW
  have h1 : f c.1 = (q c.1) j * ℓ (direction j (q c.1)) := by rw [C.func _ hc.2, tw_blow]
  have h2 : f c.1 ≠ 0 := by
    have h3 : f c.1 = Complex.exp c.2 := hc.1
    rw [h3]; exact Complex.exp_ne_zero _
  obtain ⟨σ, hσY, hfσ, hσ, hP⟩ := tw_end_nhds hA C (y := scaleNormal j 0 (q c.1))
    (by simp [scaleNormal]) (by rw [tw_dir]; rw [h1] at h2; exact right_ne_zero_of_mul h2)
  obtain ⟨W', hW', hyW', h3⟩ := hP (fun c => s c = 0)
    (h σ ⟨⟨hσY, by rw [hfσ]; exact one_ne_zero, by rw [hσ]; exact hcW⟩, hfσ⟩)
  exact transfer_local M C.base i s hs W' hW' h3 c hc hyW'

theorem tw_Wh {f : Space n → ℂ} (hA : Act r f)
    {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)} {q : Space n → Space n}
    (C : Chart r f j ℓ Y q) {W : Set (Space n)} {h : Space n → EReal} {c : Space n × ℂ} :
    c ∈ Wh r f (tw_O f j Y q W ∩ {v | f v = 1}) h ↔
      c ∈ Cov f Y ∧ scaleNormal j 0 (q c.1) ∈ W ∧ (c.2.re : EReal) < h (r (f c.1)⁻¹ c.1) := by
  have hne : c ∈ Cover f → f c.1 ≠ 0 := by
    intro hc
    have h3 : f c.1 = Complex.exp c.2 := hc
    rw [h3]; exact Complex.exp_ne_zero _
  constructor
  · rintro ⟨hc, ⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    have h0 := hne hc
    have hY : c.1 ∈ Y := by
      have h6 := C.base.inv_Y _ h0 _ h1
      rwa [hA.act, mul_inv_cancel₀ h0, hA.one] at h6
    refine ⟨⟨hc, hY⟩, ?_, h5⟩
    rwa [C.equi _ (inv_ne_zero h0) _ hY, tw_scale0] at h3
  · rintro ⟨⟨hc, hY⟩, h3, h5⟩
    have h0 := hne hc
    have h6 : f (r (f c.1)⁻¹ c.1) = 1 := by rw [hA.hom, inv_mul_cancel₀ h0]
    refine ⟨hc, ⟨⟨C.base.inv_Y _ (inv_ne_zero h0) _ hY, by rw [h6]; exact one_ne_zero, ?_⟩, h6⟩, h5⟩
    rwa [C.equi _ (inv_ne_zero h0) _ hY, tw_scale0]

/-- Exactness of the cone at a point, written out. -/
theorem tw_exAt_iff (M : Specialization r I J K) {f : Space n → ℂ} {Y : Set (Space n)}
    {q q' : Space n → Space n} (hB : Base r f Y q q') {x : Space n} :
    (cone M hB).ExAt x ↔ ∀ (i : ℤ) (s : ∀ c : Space n × ℂ, I.V (i+1+1) c.1)
      (t : ∀ c : Space n × ℂ, K.V (i+1) c.1), On I Prod.fst (Cov f Y) (i+1+1) s →
      On K Prod.fst (Cov f Y) (i+1) t →
      (∃ W, IsOpen W ∧ x ∈ W ∧ (∀ c ∈ Cov f Y, q c.1 ∈ W → I.d (i+1+1) c.1 (s c) = 0) ∧
        ∀ c ∈ Cov f Y, q' c.1 ∈ W →
          Transfer M (LiftLog f) (i+1+1) s c + K.d (i+1) c.1 (t c) = 0) →
      ∃ (s₁ : ∀ c : Space n × ℂ, I.V (i+1) c.1) (t₁ : ∀ c : Space n × ℂ, K.V i c.1),
        On I Prod.fst (Cov f Y) (i+1) s₁ ∧ On K Prod.fst (Cov f Y) i t₁ ∧
        ∃ W, IsOpen W ∧ x ∈ W ∧
          (∀ c ∈ Cov f Y, q c.1 ∈ W → s c = -I.d (i+1) c.1 (s₁ c)) ∧
          ∀ c ∈ Cov f Y, q' c.1 ∈ W →
            t c = Transfer M (LiftLog f) (i+1) s₁ c + K.d i c.1 (t₁ c) := by
  constructor
  · rintro h i s t hs ht ⟨W, hW, hxW, h1, h2⟩
    obtain ⟨⟨⟨s₁, hs₁⟩, ⟨t₁, ht₁⟩⟩, U, hU, h3, h4⟩ := h i (⟨s, hs⟩, ⟨t, ht⟩)
      ⟨W, hW.mem_nhds hxW, fun c hc hcW => neg_eq_zero.2 (h1 c hc hcW),
        fun c hc hcW => (if_pos hc).trans (h2 c hc hcW)⟩
    obtain ⟨W', hWU, hW', hxW'⟩ := mem_nhds_iff.1 hU
    refine ⟨s₁, t₁, hs₁, ht₁, W', hW', hxW', fun c hc hcW => ?_, fun c hc hcW => ?_⟩
    · exact sub_eq_zero.1 (h3 c hc (hWU hcW))
    · exact (sub_eq_zero.1 (h4 c hc (hWU hcW))).trans (if_pos hc)
  · rintro h i ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ ⟨U, hU, h1, h2⟩
    obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.1 hU
    obtain ⟨s₁, t₁, hs₁, ht₁, W', hW', hxW', h3, h4⟩ := h i s t hs ht
      ⟨W, hW, hxW, fun c hc hcW => neg_eq_zero.1 (h1 c hc (hWU hcW)),
        fun c hc hcW => (if_pos hc).symm.trans (h2 c hc (hWU hcW))⟩
    refine ⟨(⟨s₁, hs₁⟩, ⟨t₁, ht₁⟩), W', hW'.mem_nhds hxW', fun c hc hcW => ?_, fun c hc hcW => ?_⟩
    · exact sub_eq_zero.2 (h3 c hc hcW)
    · exact sub_eq_zero.2 ((h4 c hc hcW).trans (if_pos hc).symm)

/-- Exactness of the cone at the points of the exceptional divisor off the strict transform. -/
theorem cone_exAt_smooth (M : Specialization r I J K) {f : Space n → ℂ} (hA : Act r f)
    (hI : FlabbyAlong I Prod.fst (Cover f)) (hK : FlabbyAlong K Prod.fst (Cover f))
    {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)} {q : Space n → Space n}
    (C : Chart r f j ℓ Y q) {x : Space n} (hxj : x j = 0) (hx : ℓ (direction j x) ≠ 0) :
    (cone M C.base).ExAt x := by
  rw [tw_exAt_iff]
  rintro i s t hs ht ⟨W, hW, hxW, hs0, ht0⟩
  have hsub : Cov f Y ⊆ Cover f := fun c hc => hc.1
  have hop := tw_O_open C hW
  obtain ⟨s', hs', hss⟩ := hI (i+1+1) (Prod.fst ⁻¹' Y) (C.base.open_Y.preimage continuous_fst) s hs
  have hs'C := tw_on_mono hsub hs'
  have hend := tw_end_of_nhds C hW (fun c => I.d (i+1+1) c.1 (s' c) = 0)
    (fun c hc hcW => by rw [hss c hc]; exact hs0 c hc hcW)
  have hT : ∀ c ∈ Cov f Y,
      Transfer M (LiftLog f) (i+1+1) s' c = Transfer M (LiftLog f) (i+1+1) s c := by
    intro c hc
    have h1 := transfer_local M C.base (i+1+1) (s' - s)
      ((secOn I (Cov f Y) (i+1+1)).sub_mem hs'C hs) univ isOpen_univ
      (fun c hc _ => by rw [Pi.sub_apply, hss c hc, sub_self]) c hc (mem_univ _)
    rw [map_sub] at h1
    exact sub_eq_zero.1 h1
  obtain ⟨σ₁, hσ₁, hsσ⟩ := master_inj M hA hI hK (tw_O f j Y q W) hop (fun _ => ⊤)
    continuousOn_const (fun _ _ => bot_lt_top) (i+1) s' hs' hend (-t)
    (tw_on_mono (fun c hc => ((tw_Wh hA C).1 hc).1) ((secOn K (Cov f Y) (i+1)).neg_mem ht)) (by
      intro c hc
      obtain ⟨h1, h2, -⟩ := (tw_Wh hA C).1 hc
      rw [hT c h1, Pi.neg_apply, map_neg]
      exact eq_neg_of_add_eq_zero_left (ht0 c h1 h2))
  have hσC := tw_on_mono hsub hσ₁
  have h4 : ∀ c ∈ Cov f Y, scaleNormal j 0 (q c.1) ∈ W →
      Transfer M (LiftLog f) (i+1+1) s c =
        K.d (i+1) c.1 (Transfer M (LiftLog f) (i+1) σ₁ c) := by
    intro c hc hcW
    have h5 := tw_transfer_zero M hA C (W := W) (s := s' - fun c => I.d (i+1) c.1 (σ₁ c))
      ((secOn I (Cov f Y) (i+1+1)).sub_mem hs'C (secOn_d I _ _ _ hσC))
      (fun v hv => by
        filter_upwards [hsσ v hv] with p hp
        rw [Pi.sub_apply, hp, sub_self]) c hc hcW
    rw [map_sub, Pi.sub_apply, sub_eq_zero, hT c hc] at h5
    rw [(transfer_on M C.base (i+1) σ₁ hσC).2 c hc]
    exact h5
  obtain ⟨s₁, hs₁, hs₁c, τ, hτ, hτ1⟩ := master_surj M hA hI hK (tw_O f j Y q W) hop (fun _ => ⊤)
    continuousOn_const (fun _ _ => bot_lt_top) i (t + Transfer M (LiftLog f) (i+1) σ₁)
    (tw_on_mono (fun c hc => ((tw_Wh hA C).1 hc).1)
      ((secOn K (Cov f Y) (i+1)).add_mem ht (transfer_on M C.base (i+1) σ₁ hσC).1)) (by
      intro c hc
      obtain ⟨h1, h2, -⟩ := (tw_Wh hA C).1 hc
      rw [Pi.add_apply, map_add, ← h4 c h1 h2]
      exact (add_comm _ _).trans (ht0 c h1 h2))
  obtain ⟨σ, hσY, hfσ, hσx, hP⟩ := tw_end_nhds hA C hxj hx
  have hσO : σ ∈ tw_O f j Y q W ∩ {v | f v = 1} :=
    ⟨⟨hσY, by rw [hfσ]; exact one_ne_zero, by rw [hσx]; exact hxW⟩, hfσ⟩
  obtain ⟨W₁, hW₁, hxW₁, h6⟩ := hP (fun c => s' c = I.d (i+1) c.1 (σ₁ c)) (hsσ σ hσO)
  obtain ⟨W₂, hW₂, hxW₂, h7⟩ := hP (fun c => I.d (i+1) c.1 (s₁ c) = 0) (hs₁c σ hσO)
  obtain ⟨τ', hτ', hττ⟩ := hK i (Prod.fst ⁻¹' tw_O f j Y q W) (hop.preimage continuous_fst) τ
    (tw_on_mono (fun c hc => (tw_Wh hA C).2
      ⟨⟨hc.1, hc.2.1⟩, hc.2.2.2, EReal.coe_lt_top _⟩) hτ)
  refine ⟨s₁ - σ₁, τ', (secOn I (Cov f Y) (i+1)).sub_mem (tw_on_mono hsub hs₁) hσC,
    tw_on_mono hsub hτ', W ∩ W₁ ∩ W₂, (hW.inter hW₁).inter hW₂, ⟨⟨hxW, hxW₁⟩, hxW₂⟩, ?_, ?_⟩
  · rintro c hc ⟨⟨-, hc1⟩, hc2⟩
    have h8 : s' c = I.d (i+1) c.1 (σ₁ c) := h6 c hc hc1
    have h9 : I.d (i+1) c.1 (s₁ c) = 0 := h7 c hc hc2
    rw [Pi.sub_apply, map_sub, h9, ← h8, hss c hc, zero_sub, neg_neg]
  · rintro c hc ⟨⟨hcW, -⟩, -⟩
    have h8 := hτ1 c ((tw_Wh hA C).2 ⟨hc, hcW, EReal.coe_lt_top _⟩)
    have h9 : f c.1 ≠ 0 := by
      have h3 : f c.1 = Complex.exp c.2 := hc.1
      rw [h3]; exact Complex.exp_ne_zero _
    rw [hττ c ⟨hc.1, hc.2, h9, hcW⟩, ← h8, map_sub, Pi.sub_apply, Pi.add_apply]
    abel

end Master

section Strata

theorem Sys.Frame.mono_open {M : Type} [TopologicalSpace M] {A : Sys M} {R R' : Set M}
    {E : ∀ i, AddSubgroup (A.G (i+1))} (hE : A.Frame R E) (h : R' ⊆ R) : A.Frame R' E :=
  ⟨fun i e he z hz => hE.closed i e he z (h hz), fun i z hz => hE.surj i z (h hz),
    fun i e he z hz hb z' hz' => hE.inj i e he z (h hz) hb z' (h hz')⟩

/-- Exhaustion of an open box by compact boxes around a point. -/
theorem exists_box_exhaustion {d : ℕ} {α β p : Fin d → ℝ}
    (hp : p ∈ univ.pi fun i => Ioo (α i) (β i)) :
    ∃ a b : ℕ → Fin d → ℝ, (∀ n, p ∈ Icc (a n) (b n)) ∧
      (∀ n, Icc (a n) (b n) ⊆ interior (Icc (a (n+1)) (b (n+1)))) ∧
      ⋃ n, Icc (a n) (b n) = univ.pi fun i => Ioo (α i) (β i) := by
  have hp' : ∀ i, α i < p i ∧ p i < β i := fun i => hp i (mem_univ i)
  choose a ha1 ha2 ha3 using fun i => exists_seq_strictAnti_tendsto' (hp' i).1
  choose b hb1 hb2 hb3 using fun i => exists_seq_strictMono_tendsto' (hp' i).2
  refine ⟨fun n i => a i n, fun n i => b i n,
    fun n => ⟨fun i => (ha2 i n).2.le, fun i => (hb2 i n).1.le⟩, fun n => ?_, ?_⟩
  · have h1 : (univ.pi fun i => Ioo (a i (n+1)) (b i (n+1))) ⊆
        Icc (fun i => a i (n+1)) (fun i => b i (n+1)) := fun z hz =>
      ⟨fun i => (hz i (mem_univ i)).1.le, fun i => (hz i (mem_univ i)).2.le⟩
    refine Subset.trans ?_ (interior_maximal h1
      (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo))
    intro z hz i _
    exact ⟨(ha1 i n.lt_succ_self).trans_le (hz.1 i), (hz.2 i).trans_lt (hb1 i n.lt_succ_self)⟩
  · ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩ i _
      exact ⟨(ha2 i n).1.trans_le (hn.1 i), (hn.2 i).trans_lt (hb2 i n).2⟩
    · intro hz
      have h1 : ∀ᶠ n in atTop, ∀ i, a i n ≤ z i ∧ z i ≤ b i n := by
        rw [eventually_all]
        intro i
        filter_upwards [(ha3 i).eventually_lt_const (hz i (mem_univ i)).1,
          (hb3 i).eventually_const_lt (hz i (mem_univ i)).2] with n h1 h2 using ⟨h1.le, h2.le⟩
      obtain ⟨n, hn⟩ := h1.exists
      exact ⟨n, fun i => (hn i).1, fun i => (hn i).2⟩

/-- A cocycle on an open box that is a coboundary at one point is a coboundary on the box. -/
theorem Sys.open_exact {d : ℕ} {A : Sys (Fin d → ℝ)} (hA : A.Flab) {α β : Fin d → ℝ}
    {E : ∀ i, AddSubgroup (A.G (i+1))} (hE : A.Frame (univ.pi fun i => Ioo (α i) (β i)) E)
    {p : Fin d → ℝ} (hp : p ∈ univ.pi fun i => Ioo (α i) (β i)) {i : ℤ} (s : A.G (i+1))
    (hs : ∀ z ∈ univ.pi fun i => Ioo (α i) (β i), A.d (i+1) s ∈ A.N _ z) (hb : A.Bd p s) :
    ∃ σ : A.G i, ∀ z ∈ univ.pi fun i => Ioo (α i) (β i), s - A.d i σ ∈ A.N _ z := by
  obtain ⟨a, b, hpab, hK, hU⟩ := exists_box_exhaustion hp
  have hle : ∀ n, a n ≤ b n := fun n => (hpab n).1.trans (hpab n).2
  have hsub : ∀ n, Icc (a n) (b n) ⊆ univ.pi fun i => Ioo (α i) (β i) := fun n =>
    hU ▸ subset_iUnion (fun n => Icc (a n) (b n)) n
  have hF : ∀ n, A.Frame (Icc (a n) (b n)) E := fun n => hE.mono_open (hsub n)
  rw [← hU]
  refine Sys.exhaust hA hK s (fun n => ?_) (fun n σ hσ => ?_)
  · obtain ⟨e, he, σ, hσ⟩ := (Sys.box_compact hA.soft (hle n) (hF n) i).1 s
      (fun z hz => hs z (hsub n hz))
    have hbe : A.Bd p e := by
      obtain ⟨τ, hτ⟩ := hb
      refine ⟨τ - σ, ?_⟩
      have h1 := (A.N _ p).sub_mem hτ (hσ p (hpab n))
      have h2 : e - A.d i (τ - σ) = s - A.d i τ - (s - e - A.d i σ) := by rw [map_sub]; abel
      rw [h2]; exact h1
    obtain ⟨τ, hτ⟩ := (Sys.box_compact hA.soft (hle n) (hF n) i).2 e he ⟨p, hpab n, hbe⟩
    refine ⟨σ + τ, fun z hz => ?_⟩
    have h2 : s - A.d i (σ + τ) = s - e - A.d i σ + (e - A.d i τ) := by rw [map_add]; abel
    rw [h2]; exact (A.N _ z).add_mem (hσ z hz) (hτ z hz)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
    obtain ⟨e, he, θ, hθ⟩ := (Sys.box_compact hA.soft (hle n) (hF n) j).1 σ hσ
    refine ⟨e + A.d j θ, fun z hz => ?_, fun z hz => ?_⟩
    · rw [map_add, A.dd, add_zero]
      rw [hU] at hz
      exact hE.closed j e he z hz
    · rw [← sub_sub]; exact hθ z hz

/-- Constant cohomology on open boxes: sections over a box restrict quasi-isomorphically to
sub-boxes. -/
theorem Sys.box_open {d : ℕ} {A : Sys (Fin d → ℝ)} (hA : A.Flab) {V : Set (Fin d → ℝ)}
    {E : ∀ i, AddSubgroup (A.G (i+1))} (hE : A.Frame V E) {α β α' β' : Fin d → ℝ}
    (hV : (univ.pi fun i => Ioo (α i) (β i)) ⊆ V)
    (hsub : (univ.pi fun i => Ioo (α' i) (β' i)) ⊆ univ.pi fun i => Ioo (α i) (β i))
    (hne : (univ.pi fun i => Ioo (α' i) (β' i)).Nonempty) :
    A.ExPair (univ.pi fun i => Ioo (α i) (β i)) (univ.pi fun i => Ioo (α' i) (β' i)) := by
  obtain ⟨p, hp⟩ := hne
  have hEQ := hE.mono_open hV
  have hEO := hE.mono_open (hsub.trans hV)
  intro i s hs hc
  obtain ⟨σ, hσ⟩ := Sys.open_exact hA hEQ (hsub hp) s hc ⟨0, by simpa using hs p hp⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
  have hσc : ∀ z ∈ univ.pi fun i => Ioo (α' i) (β' i), A.d (j+1) σ ∈ A.N _ z := fun z hz => by
    have := (A.N _ z).sub_mem (hs z hz) (hσ z (hsub hz))
    simpa using this
  obtain ⟨e, he, hb⟩ := hEO.surj j p hp σ (hσc p hp)
  obtain ⟨θ, hθ⟩ := Sys.open_exact hA hEO hp (σ - e) (fun z hz => by
    rw [map_sub]; exact (A.N _ z).sub_mem (hσc z hz) (hEO.closed j e he z hz)) hb
  refine ⟨σ - e - A.d j θ, hθ, fun z hz => ?_⟩
  have h2 : s - A.d (j+1) (σ - e - A.d j θ) = s - A.d (j+1) σ + A.d (j+1) e := by
    rw [map_sub, map_sub, A.dd]; abel
  rw [h2]; exact (A.N _ z).add_mem (hσ z hz) (hEQ.closed j e he z hz)

/-- Sections of `I` over the open set `Y`, as a complex over the base `B` through `q`. -/
def ofSheaf {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    (I : SheafComplex k X) (Y : Set X) (q : X → B) : Sys B where
  G i := {s : ∀ y, I.V i y // s ∈ ⨅ y ∈ Y, I.localSections i y}
  grp i := inferInstanceAs (AddCommGroup ↥(⨅ y ∈ Y, I.localSections i y))
  d i := {
    toFun := fun s => ⟨fun y => I.d i y (s.1 y), by
      have h := s.2
      simp only [Submodule.mem_iInf] at h ⊢
      exact fun y hy => I.differential i y _ (h y hy)⟩
    map_zero' := by ext y; exact map_zero _
    map_add' := by intro s t; ext y; exact map_add _ _ _ }
  dd i s := by ext y; exact I.dd i y _
  bdd := by
    obtain ⟨b, hb⟩ := I.boundedBelow
    exact ⟨b, fun i hi s => by
      ext y
      have := hb i hi y
      exact Subsingleton.elim _ _⟩
  N i z := {
    carrier := {s | ∃ U ∈ 𝓝 z, ∀ y ∈ Y, q y ∈ U → s.1 y = 0}
    zero_mem' := ⟨univ, univ_mem, fun _ _ _ => rfl⟩
    add_mem' := by
      rintro s t ⟨U, hU, h1⟩ ⟨V, hV, h2⟩
      refine ⟨U ∩ V, inter_mem hU hV, fun y hy hq => ?_⟩
      have h3 := h1 y hy hq.1
      have h4 := h2 y hy hq.2
      change s.1 y + t.1 y = 0
      rw [h3, h4, add_zero]
    neg_mem' := by
      rintro s ⟨U, hU, h1⟩
      refine ⟨U, hU, fun y hy hq => ?_⟩
      change -s.1 y = 0
      rw [h1 y hy hq, neg_zero] }
  open_N i s := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨U, hU, h⟩
    filter_upwards [eventually_mem_nhds_iff.2 hU] with z' hz'
    exact ⟨U, hz', h⟩
  d_N := by
    rintro i z s ⟨U, hU, h⟩
    refine ⟨U, hU, fun y hy hq => ?_⟩
    change I.d i y (s.1 y) = 0
    rw [h y hy hq, map_zero]

/-- The cohomology of `A` is constant along `S` near a point, with frame `E` closed on `U`. -/
structure Sys.ConstAlong {M : Type} [TopologicalSpace M] (A : Sys M) (S U : Set M)
    (E : ∀ i, AddSubgroup (A.G (i+1))) : Prop where
  closed : ∀ i, ∀ e ∈ E i, ∀ z ∈ U, A.d (i+1) e ∈ A.N _ z
  surj : ∀ i, ∀ z ∈ S ∩ U, ∀ s : A.G (i+1), A.d (i+1) s ∈ A.N _ z → ∃ e ∈ E i, A.Bd z (s - e)
  inj : ∀ i, ∀ e ∈ E i, ∀ z ∈ S ∩ U, A.Bd z e → ∀ z' ∈ S ∩ U, A.Bd z' e

/-- The differentials of `φ₀, φ` at `z` are independent on the tangent space of `S`. -/
def IndepAt {n : ℕ} {ι : Type} [Fintype ι] (S : Set (Space n)) (z : Space n) (φ₀ : Space n → ℝ)
    (φ : ι → Space n → ℝ) : Prop :=
  ∀ (c₀ : ℝ) (c : ι → ℝ), (c₀ ≠ 0 ∨ c ≠ 0) → ∃ w ∈ tangentConeAt ℂ S z,
    c₀ * fderiv ℝ φ₀ z w + ∑ i, c i * fderiv ℝ (φ i) z w ≠ 0

/-- Propagation at `z ∈ S`, on arbitrarily small neighbourhoods. -/
def Sys.StrongP {n : ℕ} (A : Sys (Space n)) (S : Set (Space n)) (z : Space n) : Prop :=
  ∀ (ι : Type) [Fintype ι] (φ₀ : Space n → ℝ) (φ : ι → Space n → ℝ), ContDiffAt ℝ 1 φ₀ z →
    (∀ i, ContDiffAt ℝ 1 (φ i) z) → φ₀ z = 0 → (∀ i, φ i z = 0) → IndepAt S z φ₀ φ →
    ∀ U ∈ 𝓝 z, ∃ W ∈ 𝓝 z, W ⊆ U ∧
      A.ExPair (W ∩ {z' | ∀ i, φ i z' < 0}) (W ∩ {z' | φ₀ z' < 0 ∧ ∀ i, φ i z' < 0})

/-- Propagation at `z ∈ S` for germs. -/
def Sys.WeakP {n : ℕ} (A : Sys (Space n)) (S : Set (Space n)) (z : Space n) : Prop :=
  ∀ (ι : Type) [Fintype ι] (φ₀ : Space n → ℝ) (φ : ι → Space n → ℝ), ContDiffAt ℝ 1 φ₀ z →
    (∀ i, ContDiffAt ℝ 1 (φ i) z) → φ₀ z = 0 → (∀ i, φ i z = 0) → IndepAt S z φ₀ φ →
    A.ExRel {z' | ∀ i, φ i z' < 0} {z' | φ₀ z' < 0 ∧ ∀ i, φ i z' < 0} z

/-- `s` is a section of `E^i` near every point of `U`. -/
def lo_Sec {k Y : Type} [Field k] [TopologicalSpace Y] (E : SheafComplex k Y) (U : Set Y) (i : ℤ)
    (s : ∀ y, E.V i y) : Prop :=
  ∀ y ∈ U, s ∈ E.localSections i y

theorem lo_Sec_extend {k Y : Type} [Field k] [TopologicalSpace Y] {E : SheafComplex k Y}
    (hE : FlabbyAlong E id univ) {U : Set Y} (hU : IsOpen U) {i : ℤ}
    {s : ∀ y, E.V i y} (hs : lo_Sec E U i s) :
    ∃ t : ∀ y, E.V i y, (∀ y, t ∈ E.localSections i y) ∧ ∀ y ∈ U, t y = s y := by
  obtain ⟨t, ht, h⟩ := hE i U hU s
    (fun y hy => ⟨s, hs y hy.2, Eventually.of_forall fun _ => rfl⟩)
  refine ⟨t, fun y => ?_, fun y hy => h y ⟨mem_univ _, hy⟩⟩
  obtain ⟨t', ht', h'⟩ := ht y (mem_univ _)
  rw [nhdsWithin_univ] at h'
  exact E.localAt i y t' t (h'.mono fun z hz => hz.symm) ht'

theorem lo_ext {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    {I : SheafComplex k X} (hI : FlabbyAlong I id univ) (Y : Set X) (q : X → B) {U : Set X}
    (hU : IsOpen U) {i : ℤ} {s : ∀ y, I.V i y} (hs : lo_Sec I U i s) :
    ∃ t : (ofSheaf I Y q).G i, ∀ y ∈ U, t.1 y = s y := by
  obtain ⟨t, ht, h⟩ := lo_Sec_extend hI hU hs
  exact ⟨⟨t, by simp only [Submodule.mem_iInf]; exact fun y _ => ht y⟩, h⟩

theorem lo_mem {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    {I : SheafComplex k X} {Y : Set X} {q : X → B} {i : ℤ} (s : (ofSheaf I Y q).G i) :
    ∀ y ∈ Y, s.1 ∈ I.localSections i y := by
  have h := s.2
  simp only [Submodule.mem_iInf] at h
  exact h

theorem ofSheaf_flab {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    {I : SheafComplex k X} (hI : FlabbyAlong I id univ) {Y : Set X} (hY : IsOpen Y) {q : X → B}
    (hq : ContinuousOn q Y) : (ofSheaf I Y q).Flab := by
  classical
  intro i ι W s hW hs
  have hop : ∀ a, IsOpen (Y ∩ q ⁻¹' W a) := fun a => hq.isOpen_inter_preimage hY (hW a)
  let t : ∀ y, I.V i y := fun y =>
    if h : ∃ a, y ∈ Y ∩ q ⁻¹' W a then (s h.choose).1 y else 0
  have ht : ∀ a, ∀ y ∈ Y ∩ q ⁻¹' W a, t y = (s a).1 y := by
    intro a y hy
    have h : ∃ a, y ∈ Y ∩ q ⁻¹' W a := ⟨a, hy⟩
    have h1 : t y = (s h.choose).1 y := dif_pos h
    rw [h1]
    obtain ⟨U, hU, h2⟩ := hs h.choose a (q y) ⟨h.choose_spec.2, hy.2⟩
    have h3 := h2 y hy.1 (mem_of_mem_nhds hU)
    exact sub_eq_zero.1 h3
  have hsec : lo_Sec I (⋃ a, Y ∩ q ⁻¹' W a) i t := by
    intro y hy
    obtain ⟨a, ha⟩ := mem_iUnion.1 hy
    exact I.localAt i y _ _ (eventually_of_mem ((hop a).mem_nhds ha)
      fun z hz => (ht a z hz).symm) (lo_mem (s a) y ha.1)
  obtain ⟨r, hr⟩ := lo_ext hI Y q (isOpen_iUnion hop) hsec
  refine ⟨r, fun a z hz => ⟨W a, (hW a).mem_nhds hz, fun y hy hqy => ?_⟩⟩
  have h1 := hr y (mem_iUnion.2 ⟨a, hy, hqy⟩)
  change r.1 y - (s a).1 y = 0
  rw [h1, ht a y ⟨hy, hqy⟩, sub_self]

/-- The resolution at one point: chain identity, injectivity and surjectivity on cohomology. -/
theorem lo_res {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
    {F : SheafComplex k X} {p : Y → X} {I : SheafComplex k Y} (R : Resolution F p I) (v : Y) :
    (∀ i x, I.d i v (R.map i v x) = R.map (i+1) v (F.d i (p v) x)) ∧
    (∀ i x, F.d (i+1) (p v) x = 0 → ∀ t, I.d i v t = R.map (i+1) v x →
      ∃ w, F.d i (p v) w = x) ∧
    (∀ i y, I.d (i+1) v y = 0 → ∃ x, F.d (i+1) (p v) x = 0 ∧
      ∃ t, I.d i v t = y - R.map (i+1) v x) := by
  obtain ⟨hc, hq⟩ := R.quasi v
  refine ⟨fun i x => ?_, fun i x hx t ht => ?_, fun i y hy => ?_⟩
  · exact eventually_top.1 (hc i (fun _ => x) trivial).2.2 ()
  · obtain ⟨w, -, hw⟩ := (hq i).1 (fun _ => x) ⟨trivial, eventually_top.2 fun _ => hx⟩
      ⟨fun _ => t, trivial, eventually_top.2 fun _ => ht⟩
    exact ⟨w (), eventually_top.1 hw ()⟩
  · obtain ⟨s, ⟨-, hs⟩, w, -, hw⟩ := (hq i).2 (fun _ => y)
      ⟨trivial, eventually_top.2 fun _ => hy⟩
    exact ⟨s (), eventually_top.1 hs (), w (), eventually_top.1 hw ()⟩

theorem lo_N_iff {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    {I : SheafComplex k X} {Y : Set X} (hY : IsOpen Y) {q : X → B} (hinj : InjOn q Y)
    (hopn : ∀ v ∈ Y, 𝓝 (q v) ≤ map q (𝓝 v)) {i : ℤ} (s : (ofSheaf I Y q).G i) {v : X}
    (hv : v ∈ Y) : s ∈ (ofSheaf I Y q).N i (q v) ↔ s.1 v = 0 := by
  constructor
  · rintro ⟨U, hU, h⟩
    exact h v hv (mem_of_mem_nhds hU)
  · intro h
    have h1 := I.uniqueGerm i v s.1 (lo_mem s v hv) h
    refine ⟨q '' ({y | s.1 y = 0} ∩ Y),
      hopn v hv (image_mem_map (inter_mem h1 (hY.mem_nhds hv))), ?_⟩
    rintro y hy ⟨y', ⟨h2, h3⟩, h4⟩
    rw [← hinj h3 hy h4]
    exact h2

theorem lo_real {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    {I : SheafComplex k X} (hI : FlabbyAlong I id univ) (Y : Set X) (q : X → B) {i : ℤ} (v : X)
    (w : I.V i v) : ∃ t : (ofSheaf I Y q).G i, t.1 v = w := by
  obtain ⟨s, hs, h⟩ := I.realize i v w
  obtain ⟨U, hU, hUo, hvU⟩ := eventually_nhds_iff.1 (I.nearby i v s hs)
  obtain ⟨t, ht⟩ := lo_ext hI Y q hUo (s := s) hU
  exact ⟨t, (ht v hvU).trans h⟩

theorem lo_Bd_iff {k X B : Type} [Field k] [TopologicalSpace X] [TopologicalSpace B]
    {I : SheafComplex k X} (hI : FlabbyAlong I id univ) {Y : Set X} (hY : IsOpen Y) {q : X → B}
    (hinj : InjOn q Y) (hopn : ∀ v ∈ Y, 𝓝 (q v) ≤ map q (𝓝 v)) {i : ℤ}
    (s : (ofSheaf I Y q).G (i+1)) {v : X} (hv : v ∈ Y) :
    (ofSheaf I Y q).Bd (q v) s ↔ ∃ w, s.1 v = I.d i v w := by
  constructor
  · rintro ⟨σ, hσ⟩
    have h := (lo_N_iff hY hinj hopn _ hv).1 hσ
    exact ⟨σ.1 v, sub_eq_zero.1 h⟩
  · rintro ⟨w, hw⟩
    obtain ⟨σ, hσ⟩ := lo_real hI Y q v w
    refine ⟨σ, (lo_N_iff hY hinj hopn _ hv).2 ?_⟩
    change s.1 v - I.d i v (σ.1 v) = 0
    rw [hσ, hw, sub_self]

/-- One degree of `Sys.ConstAlong`. -/
def lo_CA {M : Type} [TopologicalSpace M] (A : Sys M) (S U : Set M) (i : ℤ)
    (E : AddSubgroup (A.G (i+1))) : Prop :=
  (∀ e ∈ E, ∀ z ∈ U, A.d (i+1) e ∈ A.N _ z) ∧
  (∀ z ∈ S ∩ U, ∀ s : A.G (i+1), A.d (i+1) s ∈ A.N _ z → ∃ e ∈ E, A.Bd z (s - e)) ∧
  (∀ e ∈ E, ∀ z ∈ S ∩ U, A.Bd z e → ∀ z' ∈ S ∩ U, A.Bd z' e)

theorem lo_CA_mono {M : Type} [TopologicalSpace M] {A : Sys M} {S U U' : Set M} {i : ℤ}
    {E : AddSubgroup (A.G (i+1))} (h : lo_CA A S U i E) (hU : U' ⊆ U) : lo_CA A S U' i E :=
  ⟨fun e he z hz => h.1 e he z (hU hz), fun z hz => h.2.1 z ⟨hz.1, hU hz.2⟩,
    fun e he z hz hb z' hz' => h.2.2 e he z ⟨hz.1, hU hz.2⟩ hb z' ⟨hz'.1, hU hz'.2⟩⟩

theorem lo_Bd_zero {M : Type} [TopologicalSpace M] (A : Sys M) (i : ℤ) (z : M) :
    A.Bd z (0 : A.G (i+1)) :=
  ⟨0, by rw [map_zero, sub_zero]; exact (A.N _ z).zero_mem⟩

theorem lo_CA_bot {M : Type} [TopologicalSpace M] {A : Sys M} {S U : Set M} {i : ℤ}
    (h : ∀ z ∈ S ∩ U, ∀ s : A.G (i+1), A.d (i+1) s ∈ A.N _ z → A.Bd z s) :
    lo_CA A S U i ⊥ := by
  refine ⟨?_, fun z hz s hs => ⟨0, zero_mem _, by rw [sub_zero]; exact h z hz s hs⟩, ?_⟩
  · intro e he z _
    rw [AddSubgroup.mem_bot.1 he, map_zero]
    exact (A.N _ z).zero_mem
  · intro e he z _ _ z' _
    rw [AddSubgroup.mem_bot.1 he]
    exact lo_Bd_zero A i z'

theorem lo_blow_cont {n : ℕ} (j : Fin n) : Continuous (blow (n := n) j) :=
  (continuous_apply j).smul (continuous_id.update j continuous_const)

theorem lo_const_deg {k : Type} [Field k] {n : ℕ} {r : ℂ → Space n → Space n}
    {I F : SheafComplex k (Space n)} {p : Space n → Space n}
    (R : Resolution F p I) {f : Space n → ℂ} {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)}
    {q : Space n → Space n} (C : Chart r f j ℓ Y q) (hqc : ContinuousOn q Y)
    (hpq : ∀ v ∈ Y, p v = blow j (q v))
    {S : Set (Space n)} (hS : LocalSystems F (blow j) S) {z : Space n} (hz : z ∈ S) (hzj : z j ≠ 0)
    (i : ℤ) : ∃ U ∈ 𝓝 z, ∃ E, lo_CA (ofSheaf I Y q) S U i E := by
  obtain ⟨m, s, hs, hev⟩ := hS i z hz
  have hbc : Continuous (blow (n := n) j) := lo_blow_cont j
  have h1 : ∀ᶠ x : Space n in 𝓝 z, x j ≠ 0 := (continuous_apply j).continuousAt.eventually_ne hzj
  have h2 : ∀ᶠ x in 𝓝 z, ∀ l, s l ∈ F.localSections (i+1) (blow j x) :=
    eventually_all.2 fun l => (hbc.tendsto z).eventually (F.nearby _ _ _ (hs l))
  have h3 : ∀ᶠ x in 𝓝 z, ∀ l, F.d (i+1) (blow j x) (s l (blow j x)) = 0 :=
    eventually_all.2 fun l => (hbc.tendsto z).eventually
      (F.uniqueGerm _ _ _ (F.differential _ _ _ (hs l)) ((hev.self_of_nhdsWithin hz).1 l))
  have h4 := eventually_nhdsWithin_iff.1 hev
  obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 (h1.and (h2.and (h3.and h4)))
  have hT : IsOpen (Y ∩ q ⁻¹' O) := hqc.isOpen_inter_preimage C.base.open_Y hOo
  have hcl : ∀ v ∈ Y, q v ∈ O → ∀ l, F.d (i+1) (p v) (s l (p v)) = 0 := by
    intro v hv hq
    rw [hpq v hv]
    exact (hO (q v) hq).2.2.1
  have huniq : ∀ v ∈ Y, q v ∈ S ∩ O → ∀ x : F.V (i+1) (p v), F.d (i+1) (p v) x = 0 →
      ∃! c : Fin m → k, ∃ w : F.V i (p v), x = (∑ l, c l • s l (p v)) + F.d i (p v) w := by
    intro v hv hq
    rw [hpq v hv]
    exact ((hO (q v) hq.2).2.2.2 hq.1).2
  let g : (Fin m → k) → ∀ v, I.V (i+1) v := fun c v => R.map (i+1) v (∑ l, c l • s l (p v))
  have hgd : ∀ v ∈ Y, q v ∈ O → ∀ c : Fin m → k,
      F.d (i+1) (p v) (∑ l, c l • s l (p v)) = 0 := by
    intro v hv hq c
    rw [map_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [map_smul, hcl v hv hq l, smul_zero]
  have hg : ∀ c, lo_Sec I (Y ∩ q ⁻¹' O) (i+1) (g c) := by
    intro c v hv
    refine R.sections (i+1) v (fun u => ∑ l, c l • s l u) ?_
    have h5 : ∀ l, s l ∈ F.localSections (i+1) (p v) := by
      rw [hpq v hv.1]
      exact (hO (q v) hv.2).2.1
    have h6 : (fun u => ∑ l, c l • s l u) = ∑ l, c l • s l := by
      ext u
      simp [Finset.sum_apply]
    rw [h6]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (h5 l)
  let E : AddSubgroup ((ofSheaf I Y q).G (i+1)) := {
    carrier := {e | ∃ c : Fin m → k, ∀ v ∈ Y, q v ∈ O → e.1 v = g c v}
    zero_mem' := ⟨0, fun v _ _ => by
      change (0 : I.V (i+1) v) = R.map (i+1) v (∑ l, (0 : Fin m → k) l • s l (p v))
      simp⟩
    add_mem' := by
      rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
      refine ⟨c + c', fun v hv hq => ?_⟩
      change a.1 v + b.1 v = R.map (i+1) v (∑ l, (c + c') l • s l (p v))
      rw [hc v hv hq, hc' v hv hq]
      simp only [g, Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
    neg_mem' := by
      rintro a ⟨c, hc⟩
      refine ⟨-c, fun v hv hq => ?_⟩
      change -a.1 v = R.map (i+1) v (∑ l, (-c) l • s l (p v))
      rw [hc v hv hq]
      simp only [g, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, map_neg] }
  refine ⟨O, hOo.mem_nhds hzO, E, ?_, ?_, ?_⟩
  · rintro e ⟨c, hc⟩ z' hz'
    obtain ⟨v, hv, rfl⟩ := C.img z' (hO z' hz').1
    refine (lo_N_iff C.base.open_Y C.inj C.opn _ hv).2 ?_
    change I.d (i+1) v (e.1 v) = 0
    rw [hc v hv hz', (lo_res R v).1, hgd v hv hz' c, map_zero]
  · rintro z' ⟨hz'S, hz'⟩ t ht
    obtain ⟨v, hv, rfl⟩ := C.img z' (hO z' hz').1
    have ht' : I.d (i+1) v (t.1 v) = 0 := (lo_N_iff C.base.open_Y C.inj C.opn _ hv).1 ht
    obtain ⟨x, hx, t', ht1⟩ := (lo_res R v).2.2 i _ ht'
    obtain ⟨c, ⟨w, hw⟩, -⟩ := huniq v hv ⟨hz'S, hz'⟩ x hx
    obtain ⟨e, he⟩ := lo_ext R.flabby Y q hT (hg c)
    refine ⟨e, ⟨c, fun v hv hq => he v ⟨hv, hq⟩⟩, ?_⟩
    refine (lo_Bd_iff R.flabby C.base.open_Y C.inj C.opn _ hv).2 ⟨t' + R.map i v w, ?_⟩
    change t.1 v - e.1 v = _
    have h7 : R.map (i+1) v x = g c v + R.map (i+1) v (F.d i (p v) w) := by
      rw [hw, map_add]
    rw [he v ⟨hv, hz'⟩, map_add, ht1, (lo_res R v).1, h7]
    abel
  · rintro e ⟨c, hc⟩ z' ⟨hz'S, hz'⟩ hb z'' ⟨hz''S, hz''⟩
    obtain ⟨v, hv, rfl⟩ := C.img z' (hO z' hz').1
    obtain ⟨v', hv', rfl⟩ := C.img z'' (hO z'' hz'').1
    obtain ⟨w, hw⟩ := (lo_Bd_iff R.flabby C.base.open_Y C.inj C.opn _ hv).1 hb
    rw [hc v hv hz'] at hw
    obtain ⟨w', hw'⟩ := (lo_res R v).2.1 i _ (hgd v hv hz' c) w hw.symm
    have h8 := (huniq v hv ⟨hz'S, hz'⟩ _ (hgd v hv hz' c)).unique
      (y₁ := c) (y₂ := 0) ⟨0, by rw [map_zero, add_zero]⟩ ⟨w', by
        rw [hw']
        simp⟩
    refine (lo_Bd_iff R.flabby C.base.open_Y C.inj C.opn _ hv').2 ⟨0, ?_⟩
    rw [hc v' hv' hz'', map_zero, h8]
    simp [g]

/-- The resolution has constant cohomology along the strata off the exceptional divisor. -/
theorem ofSheaf_const {k : Type} [Field k] {n : ℕ} {r : ℂ → Space n → Space n}
    {I F : SheafComplex k (Space n)} (hF : Bounded F) {p : Space n → Space n} (hp : Continuous p)
    (R : Resolution F p I) {f : Space n → ℂ} {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)}
    {q : Space n → Space n} (C : Chart r f j ℓ Y q) (hqc : ContinuousOn q Y)
    (hpq : ∀ v ∈ Y, p v = blow j (q v))
    {S : Set (Space n)} (hS : LocalSystems F (blow j) S) {z : Space n} (hz : z ∈ S) (hzj : z j ≠ 0) :
    ∃ U ∈ 𝓝 z, ∃ E, (ofSheaf I Y q).ConstAlong S U E := by
  obtain ⟨b, hb⟩ := hF
  obtain ⟨b', hb'⟩ := (ofSheaf I Y q).bdd
  choose U hU E hE using lo_const_deg R C hqc hpq hS hz hzj
  have h1 : {x : Space n | x j ≠ 0} ∈ 𝓝 z := (continuous_apply j).continuousAt.eventually_ne hzj
  have key : ∀ i, ∃ E, lo_CA (ofSheaf I Y q) S
      ({x : Space n | x j ≠ 0} ∩ ⋂ i ∈ Finset.Icc (b'-1) b, U i) i E := by
    intro i
    by_cases hi : i ∈ Finset.Icc (b'-1) b
    · exact ⟨E i, lo_CA_mono (hE i) fun x hx => mem_iInter₂.1 hx.2 i hi⟩
    · refine ⟨⊥, lo_CA_bot ?_⟩
      rintro z' ⟨-, hz', -⟩ s hs
      obtain ⟨v, hv, rfl⟩ := C.img z' hz'
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
      rcases hi with hi | hi
      · rw [hb' (i+1) (by omega) s]
        exact lo_Bd_zero _ i _
      · refine (lo_Bd_iff R.flabby C.base.open_Y C.inj C.opn _ hv).2 ?_
        have hs' : I.d (i+1) v (s.1 v) = 0 := (lo_N_iff C.base.open_Y C.inj C.opn _ hv).1 hs
        obtain ⟨x, hx, t, ht⟩ := (lo_res R v).2.2 i _ hs'
        obtain ⟨w, hw⟩ := hb i hi _ x hx
        exact ⟨t + R.map i v w, by rw [map_add, ht, (lo_res R v).1, hw, sub_add_cancel]⟩
  choose E' hE' using key
  exact ⟨_, inter_mem h1 ((Filter.biInter_finset_mem _).2 fun i _ => hU i), E',
    fun i => (hE' i).1, fun i => (hE' i).2.1, fun i => (hE' i).2.2⟩

/-- A branch of the logarithm of `g` near a point where `g ≠ 0`. -/
theorem lo_log {B : Type} [TopologicalSpace B] {g : B → ℂ} (hg : Continuous g) {z : B}
    (hz : g z ≠ 0) : ∃ (U : Set B) (L : B → ℂ), IsOpen U ∧ z ∈ U ∧ ContinuousOn L U ∧
      ∀ x ∈ U, g x = Complex.exp (L x) := by
  have hc : Continuous fun x => g x / g z := hg.div_const _
  refine ⟨(fun x => g x / g z) ⁻¹' Complex.slitPlane,
    fun x => Complex.log (g z) + Complex.log (g x / g z),
    Complex.isOpen_slitPlane.preimage hc, ?_, ?_, ?_⟩
  · change g z / g z ∈ Complex.slitPlane
    rw [div_self hz]
    exact Complex.one_mem_slitPlane
  · exact continuousOn_const.add (hc.continuousOn.clog fun x hx => hx)
  · intro x hx
    rw [Complex.exp_add, Complex.exp_log hz, Complex.exp_log (Complex.slitPlane_ne_zero hx)]
    field_simp

/-- Restriction of a section on the cover to a sheet. -/
theorem lo_sheet {k X : Type} [Field k] [TopologicalSpace X] {I : SheafComplex k X} {f : X → ℂ}
    {Y : Set X} {i : ℤ} {s : ∀ c : X × ℂ, I.V i c.1} (hs : On I Prod.fst (Cov f Y) i s)
    {T : Set X} (hT : IsOpen T) (hTY : T ⊆ Y) {lam : X → ℂ} (hlam : ContinuousOn lam T)
    (hf : ∀ v ∈ T, f v = Complex.exp (lam v)) : lo_Sec I T i (fun v => s (v, lam v)) := by
  intro v hv
  obtain ⟨t, ht, h⟩ := hs (v, lam v) ⟨hf v hv, hTY hv⟩
  have h1 : Tendsto (fun y => (y, lam y)) (𝓝 v) (𝓝[Cov f Y] (v, lam v)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact continuousAt_id.prodMk (hlam.continuousAt (hT.mem_nhds hv))
    · filter_upwards [hT.mem_nhds hv] with y hy
      exact ⟨hf y hy, hTY hy⟩
  exact I.localAt i v t _ ((h1.eventually h).mono fun y hy => hy.symm) ht

/-- Sections on the sheets assemble to a section on the cover. -/
theorem lo_assemble {k X : Type} [Field k] [TopologicalSpace X] {I : SheafComplex k X}
    {f : X → ℂ} (hI : FlabbyAlong I Prod.fst (Cover f)) {T : Set X} (hT : IsOpen T)
    {lam : X → ℂ} (hlam : ContinuousOn lam T) (hf : ∀ v ∈ T, f v = Complex.exp (lam v)) (i : ℤ)
    (σ : ℤ → ∀ v, I.V i v) (hσ : ∀ m, lo_Sec I T i (σ m)) :
    ∃ t : ∀ c : X × ℂ, I.V i c.1, On I Prod.fst (Cover f) i t ∧
      ∀ c ∈ Cover f, c.1 ∈ T → ∃ m : ℤ,
        c.2 = lam c.1 + m * (2 * Real.pi * Complex.I) ∧ t c = σ m c.1 := by
  have h1 : ∀ c : X × ℂ, ∃ m : ℤ, c ∈ Cover f → c.1 ∈ T →
      c.2 = lam c.1 + m * (2 * Real.pi * Complex.I) := by
    intro c
    by_cases h : c ∈ Cover f ∧ c.1 ∈ T
    · have h2 : Complex.exp c.2 = Complex.exp (lam c.1) := by
        rw [← hf c.1 h.2]
        exact h.1.symm
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
      exact ⟨m, fun _ _ => hm⟩
    · exact ⟨0, fun h2 h3 => (h ⟨h2, h3⟩).elim⟩
  choose m hm using h1
  have h7 : On I Prod.fst (Cover f ∩ Prod.fst ⁻¹' T) i (fun c => σ (m c) c.1) := by
    intro c₀ hc₀
    refine ⟨σ (m c₀), hσ _ c₀.1 hc₀.2, ?_⟩
    have h2 : ContinuousWithinAt
        (fun c : X × ℂ => (c.2 - lam c.1) / (2 * Real.pi * Complex.I))
        (Cover f ∩ Prod.fst ⁻¹' T) c₀ := by
      refine ContinuousWithinAt.div_const
        (ContinuousWithinAt.sub continuous_snd.continuousWithinAt ?_) _
      have h8 : ContinuousAt lam c₀.1 := hlam.continuousAt (hT.mem_nhds hc₀.2)
      exact (ContinuousAt.comp (f := Prod.fst) (x := c₀) h8
        continuous_fst.continuousAt).continuousWithinAt
    have h3 : ∀ c ∈ Cover f ∩ Prod.fst ⁻¹' T,
        (c.2 - lam c.1) / (2 * Real.pi * Complex.I) = m c := by
      intro c hc
      rw [hm c hc.1 hc.2, add_sub_cancel_left,
        mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero]
    filter_upwards [Metric.tendsto_nhds.1 h2 1 one_pos, self_mem_nhdsWithin] with c h4 hc
    rw [h3 c hc, h3 c₀ hc₀, dist_eq_norm, ← Int.cast_sub, Complex.norm_intCast] at h4
    have h5 : |m c - m c₀| < 1 := by exact_mod_cast h4
    have h6 : m c = m c₀ := by
      have := Int.abs_lt_one_iff.1 h5
      omega
    rw [h6]
  obtain ⟨t, ht, h⟩ := hI i (Prod.fst ⁻¹' T) (hT.preimage continuous_fst)
    (fun c => σ (m c) c.1) h7
  exact ⟨t, ht, fun c hc hcT => ⟨m c, hm c hc hcT, h c ⟨hc, hcT⟩⟩⟩

/-- Off the exceptional divisor and the strict transform the cone is a covering of `I`. -/
theorem cone_weakP {k : Type} [Field k] {n : ℕ} {r : ℂ → Space n → Space n}
    {I K : SheafComplex k (Space n)} {J : SheafComplex k (Space n × ℂ)}
    (M : Specialization r I J K) {f : Space n → ℂ} (hI' : FlabbyAlong I id univ)
    (hI : FlabbyAlong I Prod.fst (Cover f)) {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)}
    {q : Space n → Space n} (C : Chart r f j ℓ Y q) (hqc : ContinuousOn q Y)
    {S : Set (Space n)} {z : Space n} (hzj : z j ≠ 0) (hz : ℓ (direction j z) ≠ 0)
    (hP : (ofSheaf I Y q).StrongP S z) : (cone M C.base).WeakP S z := by
  intro ι _ φ₀ φ h₀ hφ h₀z hφz hind i s hs1 hs2
  have hℓ : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hgz : ℓ (blow j z) ≠ 0 := by
    rw [blow, map_smul, smul_eq_mul]
    exact mul_ne_zero hzj hz
  obtain ⟨U₀, L, hU₀, hzU₀, hL, hLg⟩ := lo_log (g := fun x => ℓ (blow j x))
    (hℓ.comp (lo_blow_cont j)) hgz
  have hT : IsOpen (Y ∩ q ⁻¹' U₀) := hqc.isOpen_inter_preimage C.base.open_Y hU₀
  let lam : ℤ → Space n → ℂ := fun m v => L (q v) + m * (2 * Real.pi * Complex.I)
  have hL' : ContinuousOn (fun v => L (q v)) (Y ∩ q ⁻¹' U₀) :=
    hL.comp (hqc.mono inter_subset_left) fun v hv => hv.2
  have hlam : ∀ m, ContinuousOn (lam m) (Y ∩ q ⁻¹' U₀) := fun m => hL'.add continuousOn_const
  have hf' : ∀ v ∈ Y ∩ q ⁻¹' U₀, f v = Complex.exp (L (q v)) := fun v hv =>
    (C.func v hv.1).trans (hLg (q v) hv.2)
  have hf : ∀ m, ∀ v ∈ Y ∩ q ⁻¹' U₀, f v = Complex.exp (lam m v) := fun m v hv =>
    (hf' v hv).trans (Complex.exp_eq_exp_iff_exists_int.2 ⟨m, rfl⟩).symm
  have hsec : ∀ m, ∃ t : (ofSheaf I Y q).G (i+1+1),
      ∀ v ∈ Y ∩ q ⁻¹' U₀, t.1 v = s.1.1 (v, lam m v) := fun m =>
    lo_ext hI' Y q hT (lo_sheet s.1.2 hT inter_subset_left (hlam m) (hf m))
  choose t ht using hsec
  have hj : ∀ᶠ x : Space n in 𝓝 z, x j ≠ 0 := (continuous_apply j).continuousAt.eventually_ne hzj
  have hU₁ : ∀ᶠ x in 𝓝 z, x ∈ U₀ := hU₀.mem_nhds hzU₀
  have hU₂ := hU₁.and (hs1.and hs2)
  obtain ⟨W, hW, hWU, hEx⟩ := hP ι φ₀ φ h₀ hφ h₀z hφz hind _ hU₂
  have hσ : ∀ m, ∃ σ : (ofSheaf I Y q).G (i+1),
      (∀ z' ∈ W ∩ {z' | φ₀ z' < 0 ∧ ∀ i, φ i z' < 0}, σ ∈ (ofSheaf I Y q).N (i+1) z') ∧
      ∀ z' ∈ W ∩ {z' | ∀ i, φ i z' < 0},
        t m - (ofSheaf I Y q).d (i+1) σ ∈ (ofSheaf I Y q).N (i+1+1) z' := by
    intro m
    refine hEx (i+1) (t m) ?_ ?_
    · rintro z' ⟨hz'W, hz'O⟩
      obtain ⟨hz'U, h1, -⟩ := hWU hz'W
      obtain ⟨V, hV, h2, -⟩ := h1 hz'O
      refine ⟨V ∩ U₀, inter_mem hV (hU₀.mem_nhds hz'U), fun y hy hqy => ?_⟩
      rw [ht m y ⟨hy, hqy.2⟩]
      exact h2 (y, lam m y) ⟨hf m y ⟨hy, hqy.2⟩, hy⟩ hqy.1
    · rintro z' ⟨hz'W, hz'Q⟩
      obtain ⟨hz'U, -, h1⟩ := hWU hz'W
      obtain ⟨V, hV, h2, -⟩ := h1 hz'Q
      refine ⟨V ∩ U₀, inter_mem hV (hU₀.mem_nhds hz'U), fun y hy hqy => ?_⟩
      have h3 : -I.d (i+1+1) y (s.1.1 (y, lam m y)) = 0 :=
        h2 (y, lam m y) ⟨hf m y ⟨hy, hqy.2⟩, hy⟩ hqy.1
      change I.d (i+1+1) y ((t m).1 y) = 0
      rw [ht m y ⟨hy, hqy.2⟩]
      exact neg_eq_zero.1 h3
  choose σ hσO hσQ using hσ
  obtain ⟨τ, hτ, hτσ⟩ := lo_assemble hI hT hL' hf' (i+1) (fun m v => -(σ m).1 v)
    (fun m v hv => (I.localSections (i+1) v).neg_mem (lo_mem (σ m) v hv.1))
  have hτ' : On I Prod.fst (Cov f Y) (i+1) τ := by
    intro c hc
    obtain ⟨t', ht', h⟩ := hτ c hc.1
    exact ⟨t', ht', h.filter_mono (nhdsWithin_mono _ fun c hc => hc.1)⟩
  have hcont : ∀ᶠ z' in 𝓝 z, ContinuousAt φ₀ z' ∧ ∀ i, ContinuousAt (φ i) z' :=
    ((h₀.eventually (by simp)).mono fun _ h => h.continuousAt).and
      (eventually_all.2 fun i => ((hφ i).eventually (by simp)).mono fun _ h => h.continuousAt)
  refine ⟨(⟨τ, hτ'⟩, 0), ?_, ?_⟩
  · filter_upwards [hcont, eventually_mem_nhds_iff.2 hW] with z' hc hW' hz'
    have hO' : {z' | φ₀ z' < 0 ∧ ∀ i, φ i z' < 0} ∈ 𝓝 z' :=
      (hc.1.eventually_lt continuousAt_const hz'.1).and
        (eventually_all.2 fun i => (hc.2 i).eventually_lt continuousAt_const (hz'.2 i))
    refine ⟨W ∩ {z' | φ₀ z' < 0 ∧ ∀ i, φ i z' < 0}, inter_mem hW' hO', ?_, fun _ _ _ => rfl⟩
    intro c hc' hqc'
    obtain ⟨m, -, h2⟩ := hτσ c hc'.1 ⟨hc'.2, (hWU hqc'.1).1⟩
    obtain ⟨V, hV, h3⟩ := hσO m (q c.1) hqc'
    have h4 := h3 c.1 hc'.2 (mem_of_mem_nhds hV)
    change τ c = 0
    rw [h2, h4, neg_zero]
  · filter_upwards [hcont, eventually_mem_nhds_iff.2 hW, hj] with z' hc hW' hj' hz'
    have hQ' : {z' | ∀ i, φ i z' < 0} ∈ 𝓝 z' :=
      eventually_all.2 fun i => (hc.2 i).eventually_lt continuousAt_const (hz' i)
    have hj'' : {x : Space n | x j ≠ 0} ∈ 𝓝 z' :=
      (continuous_apply j).continuousAt.eventually_ne hj'
    refine ⟨W ∩ {z' | ∀ i, φ i z' < 0} ∩ {x : Space n | x j ≠ 0},
      inter_mem (inter_mem hW' hQ') hj'', ?_, ?_⟩
    · rintro ⟨v, w⟩ hc' ⟨hqc', -⟩
      have hvT : v ∈ Y ∩ q ⁻¹' U₀ := ⟨hc'.2, (hWU hqc'.1).1⟩
      obtain ⟨m, hm, h2⟩ := hτσ (v, w) hc'.1 hvT
      change w = lam m v at hm
      subst hm
      obtain ⟨V, hV, h3⟩ := hσQ m (q v) hqc'
      have h4 : (t m).1 v - I.d (i+1) v ((σ m).1 v) = 0 := h3 v hc'.2 (mem_of_mem_nhds hV)
      rw [ht m v hvT] at h4
      change s.1.1 (v, lam m v) - -(I.d (i+1) v (τ (v, lam m v))) = 0
      have h5 : I.d (i+1) v (τ (v, lam m v)) = -I.d (i+1) v ((σ m).1 v) := by
        rw [← map_neg]
        exact congrArg _ h2
      rw [h5, neg_neg]
      exact h4
    · intro c _ hqc'
      exact (hqc'.2 (by simp [scaleNormal])).elim

end Strata

section Deform
variable {M : Type} [TopologicalSpace M]

/-- Elements vanishing on `O`, with germs taken along `Q`. -/
def Sys.rel (A : Sys M) (Q O : Set M) : Sys M where
  G i := ↥(⨅ z ∈ O, A.N i z)
  grp i := inferInstance
  d i := {
    toFun := fun s => ⟨A.d i s.1, by
      have h := s.2
      simp only [AddSubgroup.mem_iInf] at h ⊢
      exact fun z hz => A.d_N i z _ (h z hz)⟩
    map_zero' := by ext; simp
    map_add' := by intro s t; ext; simp }
  dd i s := by ext; exact A.dd i _
  bdd := by
    obtain ⟨b, hb⟩ := A.bdd
    exact ⟨b, fun i hi s => by ext; exact hb i hi _⟩
  N i z := {
    carrier := {s | ∀ᶠ z' in 𝓝 z, z' ∈ Q → s.1 ∈ A.N i z'}
    zero_mem' := Eventually.of_forall fun z' _ => (A.N i z').zero_mem
    add_mem' := by
      intro s t hs ht
      filter_upwards [hs, ht] with z' h1 h2 hz
      exact (A.N i z').add_mem (h1 hz) (h2 hz)
    neg_mem' := by
      intro s hs
      filter_upwards [hs] with z' h1 hz
      exact (A.N i z').neg_mem (h1 hz) }
  open_N i s := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact eventually_eventually_nhds.2 hz
  d_N := by
    intro i z s hs
    filter_upwards [hs] with z' h1 hz
    exact A.d_N i z' _ (h1 hz)

theorem Sys.rel_flab {A : Sys M} (hA : A.Flab) {Q O : Set M} (hQ : IsOpen Q) (hO : IsOpen O) :
    (A.rel Q O).Flab := by
  intro i ι W s hW hs
  have hz : ∀ (t : (A.rel Q O).G i), ∀ z ∈ O, t.1 ∈ A.N i z := by
    intro t z hz
    have h := t.2
    simp only [AddSubgroup.mem_iInf] at h
    exact h z hz
  obtain ⟨r, hr⟩ := hA i (Option ι) (fun a => a.elim O fun a => W a ∩ Q)
    (fun a => a.elim 0 fun a => (s a).1)
    (by rintro (_ | a); exacts [hO, (hW a).inter hQ]) (by
      rintro (_ | a) (_ | b) z ⟨h1, h2⟩
      · simp [(A.N i z).zero_mem]
      · simpa using (A.N i z).neg_mem (hz (s b) z h1)
      · simpa using hz (s a) z h2
      · exact (hs a b z ⟨h1.1, h2.1⟩).self_of_nhds h1.2)
  refine ⟨⟨r, ?_⟩, fun a z hza => ?_⟩
  · simp only [AddSubgroup.mem_iInf]
    intro z hz
    simpa using hr none z hz
  · filter_upwards [(hW a).mem_nhds hza] with z' h1 h2
    exact hr (some a) z' ⟨h1, h2⟩

theorem Sys.rel_mem {A : Sys M} {Q O : Set M} {i : ℤ} (t : (A.rel Q O).G i) {z : M} (hz : z ∈ O) :
    t.1 ∈ A.N i z := by
  have h := t.2
  simp only [AddSubgroup.mem_iInf] at h
  exact h z hz

theorem Sys.rel_exAt {A : Sys M} (hA : A.Flab) {Q O : Set M} (hQ : IsOpen Q) (hO : IsOpen O)
    {z : M} (h : A.ExRel Q O z) : (A.rel Q O).ExAt z := by
  intro i s hs
  obtain ⟨σ, h1, h2⟩ := h i s.1 (Eventually.of_forall fun z' hz' => Sys.rel_mem s hz') hs
  obtain ⟨W, hW, hWo, hzW⟩ := eventually_nhds_iff.1 h1
  obtain ⟨r, hr1, hr2⟩ := hA.glue2 (hWo.inter hQ) hO σ 0 (by
    rintro z' ⟨h3, h4⟩
    simpa using hW z' h3.1 h4)
  refine ⟨⟨r, ?_⟩, ?_⟩
  · simp only [AddSubgroup.mem_iInf]
    intro z' hz'
    simpa using hr2 z' hz'
  · filter_upwards [h2, hWo.mem_nhds hzW] with z' h3 h4 h5
    have := (A.N _ z').sub_mem (h3 h5) (A.d_N _ z' _ (hr1 z' ⟨h4, h5⟩))
    have e : s.1 - A.d i σ - A.d i (r - σ) = s.1 - A.d i r := by rw [map_sub]; abel
    rw [e] at this
    exact this

/-- Non-characteristic deformation: if no level `u ∈ [a, b)` of `ρ` is characteristic, sections on
`Q` are determined up to homotopy by their restriction to `ρ < a`. -/
theorem Sys.deform [T3Space M] {A : Sys M} (hA : A.Flab) {ρ : M → ℝ} {Q C : Set M} (hQ : IsOpen Q)
    (hQC : Q ⊆ C) (hρ : ∀ z ∈ C, ContinuousAt ρ z) {a b : ℝ} (hab : a ≤ b) (hQb : ∀ z ∈ Q, ρ z < b)
    (hC : ∀ u v, a ≤ u → v < b → IsCompact (C ∩ ρ ⁻¹' Icc u v))
    (hex : ∀ u, a ≤ u → u < b → ∀ z ∈ C, ρ z = u → A.ExRel Q (Q ∩ {z | ρ z < u}) z) :
    A.ExPair Q (Q ∩ {z | ρ z < a}) := by
  classical
  intro i s hs hcl
  have hop : ∀ u, IsOpen (Q ∩ {z | ρ z < u}) := by
    intro u
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨h1, h2⟩
    exact inter_mem (hQ.mem_nhds h1) ((hρ z (hQC h1)).eventually (gt_mem_nhds h2))
  let P : Type := {p : ℝ × A.G i // a ≤ p.1 ∧ p.1 ≤ b ∧ (∀ z ∈ Q ∩ {z | ρ z < a}, p.2 ∈ A.N i z) ∧
    ∀ z ∈ Q ∩ {z | ρ z < p.1}, s - A.d i p.2 ∈ A.N _ z}
  let r : P → P → Prop := fun p p' => p.1.1 ≤ p'.1.1 ∧
    ∀ z ∈ Q ∩ {z | ρ z < p.1.1}, p'.1.2 - p.1.2 ∈ A.N _ z
  obtain ⟨m, hm⟩ : ∃ m : P, ∀ p, r m p → r p m := by
    refine exists_maximal_of_chains_bounded (r := r) ?_ ?_
    · intro c hc
      rcases c.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
      · exact ⟨⟨(a, 0), le_rfl, hab, fun z _ => (A.N _ z).zero_mem, fun z hz => by
          simpa using hs z hz⟩, fun p hp => hp.elim⟩
      have hbdd : BddAbove ((fun p : P => p.1.1) '' c) :=
        ⟨b, by rintro _ ⟨p, _, rfl⟩; exact p.2.2.1⟩
      have hne : ((fun p : P => p.1.1) '' c).Nonempty := ⟨_, p₀, hp₀, rfl⟩
      have hle : ∀ p ∈ c, p.1.1 ≤ sSup ((fun p : P => p.1.1) '' c) :=
        fun p hp => le_csSup hbdd ⟨p, hp, rfl⟩
      obtain ⟨t, ht⟩ := hA i c (fun p => Q ∩ {z | ρ z < p.1.1.1}) (fun p => p.1.1.2)
        (fun p => hop _) (by
          rintro p p' z ⟨h1, h2⟩
          by_cases hpp : p.1 = p'.1
          · rw [hpp]; simp [(A.N _ z).zero_mem]
          rcases hc p.2 p'.2 hpp with h | h
          · have := (A.N _ z).neg_mem (h.2 z h1)
            simpa using this
          · exact h.2 z h2)
      refine ⟨⟨(sSup ((fun p : P => p.1.1) '' c), t), p₀.2.1.trans (hle p₀ hp₀), csSup_le hne
        (by rintro _ ⟨p, _, rfl⟩; exact p.2.2.1), ?_, ?_⟩, fun p hp => ⟨hle p hp, ht ⟨p, hp⟩⟩⟩
      · rintro z ⟨h1, h2⟩
        have h3 := ht ⟨p₀, hp₀⟩ z ⟨h1, lt_of_lt_of_le h2 p₀.2.1⟩
        have := (A.N _ z).add_mem h3 (p₀.2.2.2.1 z ⟨h1, h2⟩)
        simpa using this
      · rintro z ⟨h1, h2⟩
        obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := exists_lt_of_lt_csSup hne h2
        have := (A.N _ z).sub_mem (p.2.2.2.2 z ⟨h1, h⟩) (A.d_N _ z _ (ht ⟨p, hp⟩ z ⟨h1, h⟩))
        simpa using this
    · rintro p₁ p₂ p₃ ⟨h1, h2⟩ ⟨h3, h4⟩
      refine ⟨h1.trans h3, fun z hz => ?_⟩
      have := (A.N _ z).add_mem (h4 z ⟨hz.1, lt_of_lt_of_le hz.2 h1⟩) (h2 z hz)
      simpa using this
  obtain ⟨⟨u, σ⟩, hau, hub, h0, hσ⟩ := m
  rcases hub.eq_or_lt with hub' | hub'
  · simp only at hub' hσ h0
    subst hub'
    exact ⟨σ, h0, fun z hz => hσ z ⟨hz, hQb z hz⟩⟩
  exfalso
  simp only at hau hub hσ hub' h0
  have hAu : IsCompact (C ∩ ρ ⁻¹' Icc u u) := hC u u hau hub'
  let e : (A.rel Q (Q ∩ {z | ρ z < u})).G (i+1) :=
    ⟨s - A.d i σ, by simp only [AddSubgroup.mem_iInf]; exact hσ⟩
  obtain ⟨τ, hτ⟩ := Sys.exact_compact (A := A.rel Q (Q ∩ {z | ρ z < u}))
    (Sys.rel_flab hA hQ (hop u)).soft (C := C ∩ ρ ⁻¹' Icc u u)
    (fun z hz => Sys.rel_exAt hA hQ (hop u)
      (hex u hau hub' z hz.1 (le_antisymm hz.2.2 hz.2.1))) i _ Subset.rfl hAu e
    (fun z _ => Eventually.of_forall fun z' hz' => by
      change A.d (i+1) (s - A.d i σ) ∈ _
      rw [map_sub, A.dd, sub_zero]
      exact hcl z' hz')
  let W' : Set M := {z | e - (A.rel Q (Q ∩ {z | ρ z < u})).d i τ ∈
      (A.rel Q (Q ∩ {z | ρ z < u})).N (i+1) z}
  have hW' : IsOpen W' := (A.rel Q (Q ∩ {z | ρ z < u})).open_N _ _
  have hAW' : C ∩ ρ ⁻¹' Icc u u ⊆ W' := hτ
  obtain ⟨v, huv, hvb, hv⟩ : ∃ v, u < v ∧ v ≤ b ∧ ∀ z ∈ C, u ≤ ρ z → ρ z < v → z ∈ W' := by
    have hK : IsCompact ((C ∩ ρ ⁻¹' Icc u ((u+b)/2)) \ W') :=
      (hC u ((u+b)/2) hau (by linarith)).diff hW'
    rcases ((C ∩ ρ ⁻¹' Icc u ((u+b)/2)) \ W').eq_empty_or_nonempty with he | hne
    · refine ⟨(u+b)/2, by linarith, by linarith, fun z hz h1 h2 => ?_⟩
      by_contra hzW
      have : z ∈ (C ∩ ρ ⁻¹' Icc u ((u+b)/2)) \ W' := ⟨⟨hz, h1, h2.le⟩, hzW⟩
      rw [he] at this
      exact this
    · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne
        (fun z hz => (hρ z hz.1.1).continuousWithinAt)
      have hz₀u : u < ρ z₀ := by
        refine lt_of_le_of_ne hz₀.1.2.1 fun h => hz₀.2 (hAW' ⟨hz₀.1.1, ?_, ?_⟩)
        · exact h.le
        · exact h.ge
      refine ⟨min (ρ z₀) ((u+b)/2), lt_min hz₀u (by linarith),
        (min_le_right _ _).trans (by linarith), fun z hz h1 h2 => ?_⟩
      by_contra hzW
      have h3 : ρ z₀ ≤ ρ z :=
        hmin ⟨⟨hz, h1, (h2.trans_le (min_le_right _ _)).le⟩, hzW⟩
      exact absurd (h2.trans_le (min_le_left _ _)) (not_lt.2 h3)
  have := (hm ⟨(v, σ + τ.1), hau.trans huv.le, hvb, fun z hz => (A.N _ z).add_mem (h0 z hz)
    (Sys.rel_mem τ ⟨hz.1, lt_of_lt_of_le hz.2 hau⟩), fun z hz => ?_⟩
    ⟨huv.le, fun z hz => by simpa using Sys.rel_mem τ hz⟩).1
  · exact absurd this (not_le.2 huv)
  · rcases lt_or_ge (ρ z) u with h | h
    · have := (A.N _ z).sub_mem (hσ z ⟨hz.1, h⟩) (A.d_N _ z _ (Sys.rel_mem τ ⟨hz.1, h⟩))
      simpa [sub_sub] using this
    · have h3 : ∀ᶠ z' in 𝓝 z, z' ∈ Q → s - A.d i σ - A.d i τ.1 ∈ A.N _ z' := hv z (hQC hz.1) h hz.2
      simpa [sub_sub] using h3.self_of_nhds hz.1

end Deform

section Tube
variable {n d c : ℕ}

/-- The part of the chart `χ` over `N` at squared distance less than `δ` from the stratum. -/
def tube (χ : OpenPartialHomeomorph (Space n) ((Fin d → ℝ) × (Fin c → ℝ))) (N : Set (Fin d → ℝ))
    (δ : ℝ) : Set (Space n) :=
  {z | z ∈ χ.source ∧ (χ z).1 ∈ N ∧ ∑ j, (χ z).2 j ^ 2 < δ}

theorem tube_open {χ : OpenPartialHomeomorph (Space n) ((Fin d → ℝ) × (Fin c → ℝ))}
    {N : Set (Fin d → ℝ)} (hN : IsOpen N) (δ : ℝ) : IsOpen (tube χ N δ) := by
  have h : IsOpen {p : (Fin d → ℝ) × (Fin c → ℝ) | p.1 ∈ N ∧ ∑ j, p.2 j ^ 2 < δ} :=
    (hN.preimage continuous_fst).inter
      (isOpen_lt (f := fun p : (Fin d → ℝ) × (Fin c → ℝ) => ∑ j, p.2 j ^ 2) (by fun_prop) continuous_const)
  exact χ.isOpen_inter_preimage h

theorem sq_small {V : Set (Fin c → ℝ)} (hV : V ∈ 𝓝 (0 : Fin c → ℝ)) :
    ∃ δ > 0, ∀ w : Fin c → ℝ, ∑ j, w j ^ 2 ≤ δ → w ∈ V := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨(r/2)^2, by positivity, fun w hw => h ?_⟩
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
  intro j
  have h1 : w j ^ 2 ≤ (r/2)^2 :=
    (Finset.single_le_sum (f := fun j => w j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hw
  rw [Real.norm_eq_abs]
  have := abs_le_of_sq_le_sq h1 (by positivity)
  linarith

theorem isCompact_shell (u v : ℝ) : IsCompact {w : Fin c → ℝ | u ≤ ∑ j, w j ^ 2 ∧ ∑ j, w j ^ 2 ≤ v} := by
  refine (isCompact_Icc (a := fun _ : Fin c => -(|v|+1)) (b := fun _ => |v|+1)).of_isClosed_subset
    ((isClosed_le (g := fun w : Fin c → ℝ => ∑ j, w j ^ 2) continuous_const (by fun_prop)).inter
      (isClosed_le (f := fun w : Fin c → ℝ => ∑ j, w j ^ 2) (by fun_prop) continuous_const)) ?_
  rintro w ⟨-, hw⟩
  have h1 : ∀ j, |w j| ≤ |v| + 1 := by
    intro j
    have h1 : w j ^ 2 ≤ v :=
      (Finset.single_le_sum (f := fun j => w j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hw
    have h2 := le_abs_self v
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith [abs_nonneg v]
  exact ⟨fun j => (abs_le.1 (h1 j)).1, fun j => (abs_le.1 (h1 j)).2⟩

/-- Sections on a tube are determined up to homotopy by their germ along the stratum. -/
theorem tube_shrink {A : Sys (Space n)} (hA : A.Flab)
    {χ : OpenPartialHomeomorph (Space n) ((Fin d → ℝ) × (Fin c → ℝ))}
    (hχ : ∀ z ∈ χ.source, ContDiffAt ℝ 1 χ z) {α β : Fin d → ℝ} (hlt : ∀ i, α i < β i) {δ : ℝ}
    (hbox : ∀ y ∈ Icc α β, ∀ w : Fin c → ℝ, ∑ j, w j ^ 2 < δ → (y, w) ∈ χ.target)
    (hW : ∀ z ∈ χ.source, (χ z).1 ∈ Icc α β → 0 < ∑ j, (χ z).2 j ^ 2 → ∑ j, (χ z).2 j ^ 2 < δ →
      ∃ S, A.WeakP S z ∧ Indep S z (Fin.snoc (α := fun _ => Space n → ℝ) (fun i z => (χ z).1 i)
          (fun z => ∑ j, (χ z).2 j ^ 2)))
    {δ' : ℝ} (h0 : 0 < δ') (h1 : δ' ≤ δ) :
    A.ExPair (tube χ (univ.pi fun i => Ioo (α i) (β i)) δ)
      (tube χ (univ.pi fun i => Ioo (α i) (β i)) δ') := by
  classical
  have hNo : IsOpen (univ.pi fun i => Ioo (α i) (β i)) :=
    isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
  have hNI : (univ.pi fun i => Ioo (α i) (β i)) ⊆ Icc α β := fun y hy =>
    ⟨fun i => (hy i (mem_univ i)).1.le, fun i => (hy i (mem_univ i)).2.le⟩
  have hρc : ∀ z ∈ χ.source, ContinuousAt (fun z => ∑ j, (χ z).2 j ^ 2) z := by
    intro z hz
    have h := χ.continuousAt hz
    have h2 : Continuous fun p : (Fin d → ℝ) × (Fin c → ℝ) => ∑ j, p.2 j ^ 2 := by fun_prop
    exact h2.continuousAt.comp h
  have hyc : ∀ z ∈ χ.source, ∀ i, ContinuousAt (fun z => (χ z).1 i) z := by
    intro z hz i
    have h := χ.continuousAt hz
    have h2 : Continuous fun p : (Fin d → ℝ) × (Fin c → ℝ) => p.1 i := by fun_prop
    exact h2.continuousAt.comp h
  have hmain := Sys.deform hA (ρ := fun z => ∑ j, (χ z).2 j ^ 2)
    (Q := tube χ (univ.pi fun i => Ioo (α i) (β i)) δ) (C := tube χ (Icc α β) δ)
    (tube_open hNo δ) (fun z hz => ⟨hz.1, hNI hz.2.1, hz.2.2⟩) (fun z hz => hρc z hz.1) h1
    (fun z hz => hz.2.2) ?_ ?_
  · have e : tube χ (univ.pi fun i => Ioo (α i) (β i)) δ ∩ {z | ∑ j, (χ z).2 j ^ 2 < δ'} =
        tube χ (univ.pi fun i => Ioo (α i) (β i)) δ' := by
      ext z
      exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2.trans_le h1⟩, h.2.2⟩⟩
    rw [e] at hmain
    exact hmain
  · intro u v _ hv
    have e : tube χ (Icc α β) δ ∩ (fun z => ∑ j, (χ z).2 j ^ 2) ⁻¹' Icc u v =
        χ.symm '' (Icc α β ×ˢ {w : Fin c → ℝ | u ≤ ∑ j, w j ^ 2 ∧ ∑ j, w j ^ 2 ≤ v}) := by
      ext z
      constructor
      · rintro ⟨h2, h3⟩
        exact ⟨χ z, ⟨h2.2.1, h3⟩, χ.left_inv h2.1⟩
      · rintro ⟨⟨y, w⟩, ⟨h2, h3⟩, rfl⟩
        have h4 := hbox y h2 w (h3.2.trans_lt hv)
        refine ⟨⟨χ.map_target h4, ?_, ?_⟩, ?_⟩
        · rw [χ.right_inv h4]; exact h2
        · rw [χ.right_inv h4]; exact h3.2.trans_lt hv
        · change u ≤ ∑ j, (χ (χ.symm (y, w))).2 j ^ 2 ∧ ∑ j, (χ (χ.symm (y, w))).2 j ^ 2 ≤ v
          rw [χ.right_inv h4]; exact h3
    rw [e]
    refine (isCompact_Icc.prod (isCompact_shell u v)).image_of_continuousOn
      (χ.continuousOn_symm.mono ?_)
    rintro ⟨y, w⟩ ⟨h2, h3⟩
    exact hbox y h2 w (h3.2.trans_lt hv)
  · intro u hu hub z hz hzu
    obtain ⟨S, hS, hind⟩ := hW z hz.1 hz.2.1 (by rw [hzu]; linarith) hz.2.2
    let p : Fin d → Prop := fun i => (χ z).1 i = α i ∨ (χ z).1 i = β i
    let ε : Fin d → ℝ := fun i => if (χ z).1 i = α i then -1 else 1
    have hε : ∀ i, ε i ≠ 0 := by intro i; simp only [ε]; split_ifs <;> norm_num
    have hd1 : ∀ i, ContDiffAt ℝ 1 (fun z => (χ z).1 i) z := fun i =>
      contDiffAt_pi.1 (hχ z hz.1).fst i
    have hd2 : ContDiffAt ℝ 1 (fun z => ∑ j, (χ z).2 j ^ 2) z :=
      ContDiffAt.sum fun j _ => (contDiffAt_pi.1 (hχ z hz.1).snd j).pow 2
    have key := hS {i // p i} (fun z' => ∑ j, (χ z').2 j ^ 2 - u)
      (fun i z' => ε i * ((χ z').1 i - (χ z).1 i)) (hd2.sub contDiffAt_const)
      (fun i => contDiffAt_const.mul ((hd1 i).sub contDiffAt_const)) (by simp [hzu]) (by simp) ?_
    · refine key.congr ?_ ?_
      all_goals
        have ha : ∀ i, ∀ᶠ z' in 𝓝 z, (¬ p i → α i < (χ z').1 i ∧ (χ z').1 i < β i) ∧
            (p i → (ε i * ((χ z').1 i - (χ z).1 i) < 0 ↔ α i < (χ z').1 i ∧ (χ z').1 i < β i)) := by
          intro i
          by_cases hp : p i
          · by_cases h2 : (χ z).1 i = α i
            · filter_upwards [(hyc z hz.1 i).eventually (gt_mem_nhds (h2.trans_lt (hlt i)))] with z' h3
              refine ⟨fun h => (h hp).elim, fun _ => ?_⟩
              rw [show ε i = -1 from if_pos h2, h2]
              constructor
              · intro h; exact ⟨by linarith, h3⟩
              · intro h; linarith [h.1]
            · have h4 : (χ z).1 i = β i := hp.resolve_left h2
              filter_upwards [(hyc z hz.1 i).eventually (lt_mem_nhds ((hlt i).trans_eq h4.symm))] with z' h3
              refine ⟨fun h => (h hp).elim, fun _ => ?_⟩
              rw [show ε i = 1 from if_neg h2, h4]
              constructor
              · intro h; exact ⟨h3, by linarith⟩
              · intro h; linarith [h.2]
          · have h2 : α i < (χ z).1 i :=
              lt_of_le_of_ne (hz.2.1.1 i) fun h => hp (Or.inl h.symm)
            have h3 : (χ z).1 i < β i := lt_of_le_of_ne (hz.2.1.2 i) fun h => hp (Or.inr h)
            filter_upwards [(hyc z hz.1 i).eventually (lt_mem_nhds h2),
              (hyc z hz.1 i).eventually (gt_mem_nhds h3)] with z' h4 h5
            exact ⟨fun _ => ⟨h4, h5⟩, fun h => (hp h).elim⟩
        filter_upwards [eventually_all.2 ha, χ.open_source.mem_nhds hz.1,
          (hρc z hz.1).eventually (gt_mem_nhds hz.2.2)] with z' h2 h3 h4
        have h5 : (∀ i : {i // p i}, ε i * ((χ z').1 i - (χ z).1 i) < 0) ↔
            z' ∈ tube χ (univ.pi fun i => Ioo (α i) (β i)) δ := by
          constructor
          · intro h
            refine ⟨h3, fun i _ => ?_, h4⟩
            by_cases hp : p i
            · exact ((h2 i).2 hp).1 (h ⟨i, hp⟩)
            · exact (h2 i).1 hp
          · rintro h ⟨i, hp⟩
            exact ((h2 i).2 hp).2 (h.2.1 i (mem_univ i))
      · exact h5
      · simp only [Set.mem_ofPred_eq, mem_inter_iff, h5, sub_neg]
        exact and_comm
    · intro c₀ c' hc
      have hsnoc : (Fin.snoc (α := fun _ => ℝ)
          (fun i => if h : p i then c' ⟨i, h⟩ * ε i else 0) c₀ : Fin (d+1) → ℝ) ≠ 0 := by
        intro h
        rcases hc with hc | hc
        · apply hc
          have := congrFun h (Fin.last d)
          simpa using this
        · apply hc
          funext ⟨i, hi⟩
          have := congrFun h (Fin.castSucc i)
          simp only [Fin.snoc_castSucc, Pi.zero_apply, dif_pos hi] at this
          exact (mul_eq_zero.1 this).resolve_right (hε i)
      obtain ⟨w, hw, hw2⟩ := hind _ hsnoc
      refine ⟨w, hw, fun h => hw2 ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have e1 : ∀ i : {i // p i}, c' i * (fderiv ℝ (fun z' => ε i * ((χ z').1 i - (χ z).1 i)) z) w =
          (fun i : Fin d => (if h : p i then c' ⟨i, h⟩ * ε i else 0) *
            (fderiv ℝ (fun z => (χ z).1 i) z) w) i := by
        rintro ⟨i, hi⟩
        have h2 : DifferentiableAt ℝ (fun z => (χ z).1 i) z := (hd1 i).differentiableAt (by norm_num)
        simp only [dif_pos hi]
        rw [fderiv_const_mul (h2.sub_const _), fderiv_sub_const]
        exact (mul_assoc _ _ _).symm
      have e2 : ∑ i : {i // p i}, c' i * (fderiv ℝ (fun z' => ε i * ((χ z').1 i - (χ z).1 i)) z) w =
          ∑ i : Fin d, (if h : p i then c' ⟨i, h⟩ * ε i else 0) *
            (fderiv ℝ (fun z => (χ z).1 i) z) w := by
        rw [Finset.sum_congr rfl fun i _ => e1 i,
          ← Finset.sum_subtype (Finset.univ.filter p) (by simp)
            (fun i : Fin d => (if h : p i then c' ⟨i, h⟩ * ε i else 0) *
              (fderiv ℝ (fun z => (χ z).1 i) z) w), Finset.sum_filter_of_ne]
        intro i _ h2
        by_contra hp
        exact h2 (by rw [dif_neg hp, zero_mul])
      have e3 : c₀ * (fderiv ℝ (fun z' => ∑ j, (χ z').2 j ^ 2 - u) z) w +
          ∑ i : {i // p i}, c' i * (fderiv ℝ (fun z' => ε i * ((χ z').1 i - (χ z).1 i)) z) w = 0 := h
      rw [e2, fderiv_sub_const, add_comm] at e3
      exact e3

end Tube

section Push
variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']

/-- Direct image of the restriction to `W` along `g`. -/
def Sys.push (A : Sys M) (W : Set M) (g : M → M') : Sys M' where
  G := A.G
  d := A.d
  dd := A.dd
  bdd := A.bdd
  N i y := {
    carrier := {s | ∃ U ∈ 𝓝 y, ∀ z ∈ W, g z ∈ U → s ∈ A.N i z}
    zero_mem' := ⟨univ, univ_mem, fun z _ _ => (A.N i z).zero_mem⟩
    add_mem' := by
      rintro s t ⟨U, hU, h1⟩ ⟨V, hV, h2⟩
      exact ⟨U ∩ V, inter_mem hU hV, fun z hz hg =>
        (A.N i z).add_mem (h1 z hz hg.1) (h2 z hz hg.2)⟩
    neg_mem' := by
      rintro s ⟨U, hU, h1⟩
      exact ⟨U, hU, fun z hz hg => (A.N i z).neg_mem (h1 z hz hg)⟩ }
  open_N i s := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨U, hU, h⟩
    filter_upwards [eventually_mem_nhds_iff.2 hU] with y' hy'
    exact ⟨U, hy', h⟩
  d_N := by
    rintro i y s ⟨U, hU, h⟩
    exact ⟨U, hU, fun z hz hg => A.d_N i z s (h z hz hg)⟩

theorem Sys.push_flab {A : Sys M} (hA : A.Flab) {W : Set M} (hW : IsOpen W) {g : M → M'}
    (hg : ContinuousOn g W) : (A.push W g).Flab := by
  intro i ι V s hV hs
  obtain ⟨r, hr⟩ := hA i ι (fun a => W ∩ g ⁻¹' V a) s
    (fun a => hg.isOpen_inter_preimage hW (hV a)) (by
      rintro a b z ⟨h1, h2⟩
      obtain ⟨U, hU, h⟩ := hs a b (g z) ⟨h1.2, h2.2⟩
      exact h z h1.1 (mem_of_mem_nhds hU))
  exact ⟨r, fun a y hy => ⟨V a, (hV a).mem_nhds hy, fun z hz hgz => hr a z ⟨hz, hgz⟩⟩⟩

theorem Sys.push_mem {A : Sys M} {W : Set M} {g : M → M'} {i : ℤ} {s : A.G i} {z : M} (hz : z ∈ W)
    (h : s ∈ (A.push W g).N i (g z)) : s ∈ A.N i z := by
  obtain ⟨U, hU, h⟩ := h
  exact h z hz (mem_of_mem_nhds hU)

theorem Sys.ExPair.of_push {A : Sys M} {W : Set M} {g : M → M'} {Q O : Set M'} (hQ : IsOpen Q)
    (hO : IsOpen O) (h : (A.push W g).ExPair Q O) : A.ExPair (W ∩ g ⁻¹' Q) (W ∩ g ⁻¹' O) := by
  intro i s hs hcl
  obtain ⟨σ, h1, h2⟩ := h i s (fun y hy => ⟨O, hO.mem_nhds hy, fun z hz hg => hs z ⟨hz, hg⟩⟩)
    (fun y hy => ⟨Q, hQ.mem_nhds hy, fun z hz hg => hcl z ⟨hz, hg⟩⟩)
  exact ⟨σ, fun z hz => Sys.push_mem hz.1 (h1 _ hz.2), fun z hz => Sys.push_mem hz.1 (h2 _ hz.2)⟩

end Push

section Step
variable {n d c : ℕ}

/-- Around every point of `G` there are arbitrarily small boxes on which tubes can be shrunk. -/
theorem tube_small {A : Sys (Space n)} (hA : A.Flab)
    {χ : OpenPartialHomeomorph (Space n) ((Fin d → ℝ) × (Fin c → ℝ))}
    (hχ : ∀ z ∈ χ.source, ContDiffAt ℝ 1 χ z) {G : Set (Fin d → ℝ)} (hG : IsOpen G) {δ : ℝ}
    (hbox : ∀ y ∈ G, ∀ w : Fin c → ℝ, ∑ j, w j ^ 2 < δ → (y, w) ∈ χ.target)
    (hW : ∀ z ∈ χ.source, (χ z).1 ∈ G → 0 < ∑ j, (χ z).2 j ^ 2 → ∑ j, (χ z).2 j ^ 2 < δ →
      ∃ S, A.WeakP S z ∧ Indep S z (Fin.snoc (α := fun _ => Space n → ℝ) (fun i z => (χ z).1 i)
          (fun z => ∑ j, (χ z).2 j ^ 2)))
    {y : Fin d → ℝ} (hy : y ∈ G) {U : Set (Fin d → ℝ)} (hU : U ∈ 𝓝 y) :
    ∃ N ∈ 𝓝 y, N ⊆ U ∩ G ∧ ∀ δ', 0 < δ' → δ' ≤ δ → A.ExPair (tube χ N δ) (tube χ N δ') := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (hG.mem_nhds hy))
  have hI : Icc (fun i => y i - r/2) (fun i => y i + r/2) ⊆ U ∩ G := by
    refine Subset.trans (fun z hz => ?_) h
    rw [Metric.mem_ball]
    refine ((dist_pi_le_iff (by positivity)).2 fun i => ?_).trans_lt (half_lt_self hr)
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hz.1 i], by linarith [hz.2 i]⟩
  have hNI : (univ.pi fun i => Ioo (y i - r/2) (y i + r/2)) ⊆
      Icc (fun i => y i - r/2) (fun i => y i + r/2) := fun y hy =>
    ⟨fun i => (hy i (mem_univ i)).1.le, fun i => (hy i (mem_univ i)).2.le⟩
  refine ⟨univ.pi fun i => Ioo (y i - r/2) (y i + r/2), ?_, hNI.trans hI, fun δ' h1 h2 => ?_⟩
  · exact (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo).mem_nhds fun i _ =>
      ⟨by linarith, by linarith⟩
  · exact tube_shrink hA hχ (fun i => by linarith) (fun y hy => hbox y (hI hy).2)
      (fun z hz h3 => hW z hz (hI h3).2) h1 h2

/-- A class near the fibre over `y` is trivial as soon as it is trivial at the point of the
stratum over `y`. -/
theorem tube_bd {A : Sys (Space n)} (hA : A.Flab)
    {χ : OpenPartialHomeomorph (Space n) ((Fin d → ℝ) × (Fin c → ℝ))}
    (hχ : ∀ z ∈ χ.source, ContDiffAt ℝ 1 χ z) {G V : Set (Fin d → ℝ)} (hG : IsOpen G) (hGV : G ⊆ V)
    {δ : ℝ} (hδ : 0 < δ)
    (hbox : ∀ y ∈ G, ∀ w : Fin c → ℝ, ∑ j, w j ^ 2 < δ → (y, w) ∈ χ.target)
    (hW : ∀ z ∈ χ.source, (χ z).1 ∈ G → 0 < ∑ j, (χ z).2 j ^ 2 → ∑ j, (χ z).2 j ^ 2 < δ →
      ∃ S, A.WeakP S z ∧ Indep S z (Fin.snoc (α := fun _ => Space n → ℝ) (fun i z => (χ z).1 i)
          (fun z => ∑ j, (χ z).2 j ^ 2)))
    {y : Fin d → ℝ} (hy : y ∈ G) {i : ℤ} {s : A.G (i+1)}
    (hs : A.d (i+1) s ∈ (A.push (tube χ V δ) (fun z => (χ z).1)).N (i+1+1) y)
    (hb : A.Bd (χ.symm (y, 0)) s) : (A.push (tube χ V δ) (fun z => (χ z).1)).Bd y s := by
  obtain ⟨U₁, hU₁, h1⟩ := hs
  obtain ⟨σ, hσ⟩ := hb
  have ht : (y, (0 : Fin c → ℝ)) ∈ χ.target := hbox y hy 0 (by simpa using hδ)
  have h2 : ∀ᶠ p in 𝓝 (y, (0 : Fin c → ℝ)), s - A.d i σ ∈ A.N _ (χ.symm p) :=
    (χ.continuousAt_symm ht).eventually ((A.open_N _ _).mem_nhds hσ)
  rw [nhds_prod_eq] at h2
  obtain ⟨U₂, hU₂, V₂, hV₂, h3⟩ := Filter.mem_prod_iff.1 h2
  obtain ⟨δ', hδ', h4⟩ := sq_small hV₂
  obtain ⟨N, hN, hNU, h5⟩ := tube_small hA hχ hG hbox hW hy (inter_mem hU₁ hU₂)
  obtain ⟨τ, -, hτ⟩ := h5 (min δ' δ) (lt_min hδ' hδ) (min_le_right _ _) i (s - A.d i σ) (by
      rintro z ⟨hz1, hz2, hz3⟩
      have : (χ z) ∈ U₂ ×ˢ V₂ := ⟨(hNU hz2).1.2, h4 _ (hz3.le.trans (min_le_left _ _))⟩
      have := h3 this
      rwa [Set.mem_ofPred_eq, χ.left_inv hz1] at this) (by
      rintro z ⟨hz1, hz2, hz3⟩
      rw [map_sub, A.dd, sub_zero]
      exact h1 z ⟨hz1, hGV (hNU hz2).2, hz3⟩ (hNU hz2).1.1)
  refine ⟨σ + τ, N, hN, fun z hz hg => ?_⟩
  have := hτ z ⟨hz.1, hg, hz.2.2⟩
  rw [sub_sub, ← map_add] at this
  exact this

theorem Sys.StrongP.weakP {A : Sys (Space n)} {S : Set (Space n)} {z : Space n}
    (h : A.StrongP S z) : A.WeakP S z := by
  intro ι _ φ₀ φ h1 h2 h3 h4 h5 i s hs hcl
  obtain ⟨W, hW, hWU, h6⟩ := h ι φ₀ φ h1 h2 h3 h4 h5 _ (inter_mem hs hcl)
  obtain ⟨σ, h7, h8⟩ := h6 i s (fun z' hz' => (hWU hz'.1).1 hz'.2) (fun z' hz' => (hWU hz'.1).2 hz'.2)
  exact ⟨σ, by filter_upwards [hW] with z' h9 h10 using h7 z' ⟨h9, h10⟩,
    by filter_upwards [hW] with z' h9 h10 using h8 z' ⟨h9, h10⟩⟩

/-- Small product neighbourhoods in a tube. -/
theorem tube_nhds {χ : OpenPartialHomeomorph (Space n) ((Fin d → ℝ) × (Fin c → ℝ))} {x : Space n}
    (hx : x ∈ χ.source) (hx0 : χ x = 0) {U : Set (Space n)} (hU : U ∈ 𝓝 x) :
    ∃ ε > 0, ∃ δ > 0, ∀ y : Fin d → ℝ, (∀ i, |y i| < ε) → ∀ w : Fin c → ℝ, ∑ j, w j ^ 2 < δ →
      (y, w) ∈ χ.target ∧ χ.symm (y, w) ∈ U := by
  have ht : (0 : (Fin d → ℝ) × (Fin c → ℝ)) ∈ χ.target := hx0 ▸ χ.map_source hx
  have h1 : ∀ᶠ p in 𝓝 (0 : (Fin d → ℝ) × (Fin c → ℝ)), p ∈ χ.target ∧ χ.symm p ∈ U := by
    have h2 : χ.symm ⁻¹' U ∈ 𝓝 (0 : (Fin d → ℝ) × (Fin c → ℝ)) := by
      refine (χ.continuousAt_symm ht).preimage_mem_nhds ?_
      rw [← hx0, χ.left_inv hx]
      exact hU
    exact inter_mem (χ.open_target.mem_nhds ht) h2
  rw [Prod.zero_eq_mk, nhds_prod_eq] at h1
  obtain ⟨U₂, hU₂, V₂, hV₂, h3⟩ := Filter.mem_prod_iff.1 h1
  obtain ⟨δ, hδ, h4⟩ := sq_small hV₂
  obtain ⟨ε, hε, h5⟩ := Metric.mem_nhds_iff.1 hU₂
  refine ⟨ε, hε, δ, hδ, fun y hy w hw => h3 ⟨h5 ?_, h4 w hw.le⟩⟩
  rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
  exact hy

end Step

section Propagate
variable {n : ℕ}

theorem indep_of_indepAt {ι : Type} [Fintype ι] {S : Set (Space n)} {z : Space n} {φ₀ : Space n → ℝ}
    {φ : ι → Space n → ℝ} (h : IndepAt S z φ₀ φ) {m : ℕ} (e : ι ≃ Fin m) :
    Indep S z (Fin.cons (α := fun _ => Space n → ℝ) φ₀ fun i => φ (e.symm i)) := by
  intro c hc
  have hc' : c 0 ≠ 0 ∨ (fun i => c (Fin.succ (e i))) ≠ 0 := by
    by_contra h1
    push_neg at h1
    apply hc
    funext i
    refine Fin.cases h1.1 (fun i => ?_) i
    simpa using congrFun h1.2 (e.symm i)
  obtain ⟨w, hw, h2⟩ := h _ _ hc'
  refine ⟨w, hw, fun h3 => h2 ?_⟩
  rw [Fin.sum_univ_succ] at h3
  simp only [Fin.cons_zero, Fin.cons_succ] at h3
  rw [← h3]
  congr 1
  rw [← Equiv.sum_comp e]
  simp

/-- Propagation at a point of `T` from propagation on the larger strata and constancy along `T`. -/
theorem strongP_step {P : Set (Set (Space n))} (hP : P.Finite) (hcov : ⋃₀ P = univ)
    (hS : ∀ S ∈ P, Stratum S)
    (hfr : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → (closure S ∩ T).Nonempty → T ⊆ closure S ∧ WhitneyB S T)
    (hdis : P.Pairwise Disjoint) {A : Sys (Space n)} (hA : A.Flab) {T : Set (Space n)} (hT : T ∈ P)
    {x : Space n} (hx : x ∈ T) {U₀ : Set (Space n)} (hU₀ : U₀ ∈ 𝓝 x)
    (hw : ∀ z ∈ U₀, ∀ S ∈ P, S ≠ T → z ∈ S → A.WeakP S z)
    {E : ∀ i, AddSubgroup (A.G (i+1))} (hE : A.ConstAlong T U₀ E) : A.StrongP T x := by
  classical
  intro ι _ φ₀ φ h1 h2 h3 h4 hind U hU
  let e := Fintype.equivFin ι
  obtain ⟨d, c, hmd, χ, hxs, hχx, hχ, hφ, hTχ, hind2⟩ := exists_tube P hP hS hfr hdis hT hx
    (Fin.cons (α := fun _ => Space n → ℝ) φ₀ fun i => φ (e.symm i))
    (fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp [h1, h2])
    (fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp [h3, h4])
    (indep_of_indepAt hind e)
  obtain ⟨ε, hε, δ, hδ, htube⟩ := tube_nhds hxs hχx (inter_mem hU₀ hU)
  let V : Set (Fin d → ℝ) := univ.pi fun _ => Ioo (-ε) ε
  have hVo : IsOpen V := isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
  have hV : ∀ y ∈ V, ∀ i, |y i| < ε := fun y hy i => abs_lt.2 (hy i (mem_univ i))
  have hz : ∀ z ∈ tube χ V δ, z ∈ U₀ ∩ U := by
    rintro z ⟨h5, h6, h7⟩
    have := (htube _ (hV _ h6) _ h7).2
    rwa [Prod.mk.eta, χ.left_inv h5] at this
  have hbox : ∀ y ∈ V, ∀ w : Fin c → ℝ, ∑ j, w j ^ 2 < δ → (y, w) ∈ χ.target :=
    fun y hy w hw => (htube y (hV y hy) w hw).1
  have hW : ∀ z ∈ χ.source, (χ z).1 ∈ V → 0 < ∑ j, (χ z).2 j ^ 2 → ∑ j, (χ z).2 j ^ 2 < δ →
      ∃ S, A.WeakP S z ∧ Indep S z (Fin.snoc (α := fun _ => Space n → ℝ) (fun i z => (χ z).1 i)
          (fun z => ∑ j, (χ z).2 j ^ 2)) := by
    intro z h5 h6 h7 h8
    obtain ⟨S, hSP, hzS⟩ := mem_sUnion.1 (hcov.symm ▸ mem_univ z : z ∈ ⋃₀ P)
    have hST : S ≠ T := by
      rintro rfl
      rw [(hTχ z h5).1 hzS] at h7
      simp at h7
    exact ⟨S, hw z (hz z ⟨h5, h6, h8⟩).1 S hSP hST hzS, hind2 S hSP hST z ⟨hzS, h5⟩⟩
  let B := A.push (tube χ V δ) (fun z => (χ z).1)
  have hgc : ContinuousOn (fun z => (χ z).1) (tube χ V δ) := fun z hz =>
    (continuous_fst.continuousAt.comp (χ.continuousAt hz.1)).continuousWithinAt
  have hB : B.Flab := Sys.push_flab hA (tube_open hVo δ) hgc
  have hpt : ∀ y ∈ V, χ.symm (y, 0) ∈ T ∩ U₀ ∧ χ.symm (y, 0) ∈ tube χ V δ ∧
      (χ (χ.symm (y, 0))).1 = y := by
    intro y hy
    have h5 := hbox y hy 0 (by simpa using hδ)
    have h6 : χ.symm (y, 0) ∈ tube χ V δ := by
      refine ⟨χ.map_target h5, ?_, ?_⟩
      · rw [χ.right_inv h5]; exact hy
      · rw [χ.right_inv h5]; simpa using hδ
    refine ⟨⟨(hTχ _ h6.1).2 ?_, (hz _ h6).1⟩, h6, ?_⟩
    · rw [χ.right_inv h5]
    · rw [χ.right_inv h5]
  have hbd : ∀ y ∈ V, ∀ i (s : A.G (i+1)), B.d (i+1) s ∈ B.N _ y → A.Bd (χ.symm (y, 0)) s →
      B.Bd y s := fun y hy i s hs hb => tube_bd hA hχ hVo Subset.rfl hδ hbox hW hy hs hb
  have hdown : ∀ y ∈ V, ∀ i (s : A.G i), s ∈ B.N i y → s ∈ A.N i (χ.symm (y, 0)) := by
    intro y hy i s hs
    refine Sys.push_mem (W := tube χ V δ) (g := fun z => (χ z).1) (hpt y hy).2.1 ?_
    rw [(hpt y hy).2.2]
    exact hs
  have hEcl : ∀ i, ∀ e ∈ E i, ∀ y ∈ V, B.d (i+1) e ∈ B.N _ y := fun i e he y _ =>
    ⟨univ, univ_mem, fun z hz' _ => hE.closed i e he z (hz z hz').1⟩
  have hF : B.Frame V E := by
    refine ⟨hEcl, ?_, ?_⟩
    · intro i y hy s hs
      obtain ⟨e, he, h5⟩ := hE.surj i _ (hpt y hy).1 s (hdown y hy _ _ hs)
      refine ⟨e, he, hbd y hy i _ ?_ h5⟩
      exact (congrArg (fun t => t ∈ B.N (i+1+1) y) ((B.d (i+1)).map_sub s e)).mpr
        ((B.N _ y).sub_mem hs (hEcl i e he y hy))
    · rintro i e he y hy ⟨σ, hσ⟩ y' hy'
      exact hbd y' hy' i e (hEcl i e he y' hy') (hE.inj i e he _ (hpt y hy).1
        ⟨σ, hdown y hy _ _ hσ⟩ _ (hpt y' hy').1)
  let β : Fin d → ℝ := fun i => if ∃ a : ι, i = Fin.castLE hmd (Fin.succ (e a)) then 0 else ε
  let β' : Fin d → ℝ := fun i => if i = Fin.castLE hmd 0 then 0 else β i
  have hβ : ∀ i, 0 ≤ β i ∧ β i ≤ ε := by
    intro i; simp only [β]; split_ifs <;> constructor <;> linarith
  have hβ' : ∀ i, 0 ≤ β' i ∧ β' i ≤ β i := by
    intro i; simp only [β']; split_ifs
    · exact ⟨le_rfl, (hβ i).1⟩
    · exact ⟨(hβ i).1, le_rfl⟩
  have key := Sys.box_open hB hF (α := fun _ => -ε) (β := β) (α' := fun _ => -ε) (β' := β')
    (fun y hy i _ => ⟨(hy i (mem_univ i)).1, (hy i (mem_univ i)).2.trans_le (hβ i).2⟩)
    (fun y hy i _ => ⟨(hy i (mem_univ i)).1, (hy i (mem_univ i)).2.trans_le (hβ' i).2⟩)
    ⟨fun _ => -ε/2, fun i _ => ⟨by simp only; linarith, by have := (hβ' i).1; simp only; linarith⟩⟩
  have key2 := key.of_push (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo)
    (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo)
  have hφ0 : ∀ z ∈ χ.source, (χ z).1 (Fin.castLE hmd 0) = φ₀ z := fun z hz => by
    simpa using hφ z hz 0
  have hφ1 : ∀ z ∈ χ.source, ∀ a, (χ z).1 (Fin.castLE hmd (Fin.succ (e a))) = φ a z :=
    fun z hz a => by simpa using hφ z hz (Fin.succ (e a))
  have hQ : ∀ z ∈ tube χ V δ, (χ z).1 ∈ (univ.pi fun i => Ioo (-ε) (β i)) ↔ ∀ a, φ a z < 0 := by
    intro z hz'
    constructor
    · intro h a
      have := (h (Fin.castLE hmd (Fin.succ (e a))) (mem_univ _)).2
      rw [hφ1 z hz'.1 a] at this
      simpa [β] using this
    · intro h i _
      refine ⟨(hz'.2.1 i (mem_univ i)).1, ?_⟩
      by_cases h5 : ∃ a : ι, i = Fin.castLE hmd (Fin.succ (e a))
      · rw [show β i = 0 from if_pos h5]
        obtain ⟨a, rfl⟩ := h5
        rw [hφ1 z hz'.1 a]
        exact h a
      · rw [show β i = ε from if_neg h5]
        exact (hz'.2.1 i (mem_univ i)).2
  have hO : ∀ z ∈ tube χ V δ, (χ z).1 ∈ (univ.pi fun i => Ioo (-ε) (β' i)) ↔
      φ₀ z < 0 ∧ ∀ a, φ a z < 0 := by
    intro z hz'
    rw [← hQ z hz', ← hφ0 z hz'.1]
    constructor
    · intro h
      refine ⟨?_, fun i _ => ⟨(h i (mem_univ i)).1, (h i (mem_univ i)).2.trans_le (hβ' i).2⟩⟩
      have := (h (Fin.castLE hmd 0) (mem_univ _)).2
      simpa [β'] using this
    · rintro ⟨h5, h6⟩ i _
      refine ⟨(h6 i (mem_univ i)).1, ?_⟩
      by_cases h7 : i = Fin.castLE hmd 0
      · rw [show β' i = 0 from if_pos h7, h7]; exact h5
      · rw [show β' i = β i from if_neg h7]; exact (h6 i (mem_univ i)).2
  refine ⟨tube χ V δ, (tube_open hVo δ).mem_nhds ⟨hxs, ?_, ?_⟩, fun z hz' => (hz z hz').2, ?_⟩
  · rw [hχx]; exact fun i _ => ⟨by simpa using hε, by simpa using hε⟩
  · rw [hχx]; simpa using hδ
  · have e1 : tube χ V δ ∩ (fun z => (χ z).1) ⁻¹' (univ.pi fun i => Ioo (-ε) (β i)) =
        tube χ V δ ∩ {z' | ∀ i, φ i z' < 0} := by
      ext z; exact and_congr_right fun h => hQ z h
    have e2 : tube χ V δ ∩ (fun z => (χ z).1) ⁻¹' (univ.pi fun i => Ioo (-ε) (β' i)) =
        tube χ V δ ∩ {z' | φ₀ z' < 0 ∧ ∀ i, φ i z' < 0} := by
      ext z; exact and_congr_right fun h => hO z h
    rw [← e1, ← e2]
    exact key2

theorem algebraic_closed {S : Set (Space n)} (h : Algebraic S) : IsClosed S := by
  obtain ⟨P, rfl⟩ := h
  have : {x : Space n | ∀ p ∈ P, MvPolynomial.eval x p = 0} =
      ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by ext; simp
  rw [this]
  exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

theorem stratum_antisymm {S T : Set (Space n)} (hS : Stratum S) (hT : Stratum T)
    (h1 : S ⊆ closure T) (h2 : T ⊆ closure S) (hd : Disjoint S T) : False := by
  obtain ⟨⟨A, B, hA, hB, rfl⟩, -, ⟨x, hx⟩, -⟩ := hS
  obtain ⟨⟨A', B', hA', hB', rfl⟩, -, -, -⟩ := hT
  have h3 : x ∈ closure (A' ∩ B'ᶜ) := h1 hx
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h3 Bᶜ (algebraic_closed hB).isOpen_compl hx.2
  have h4 : closure (A ∩ Bᶜ) ⊆ A := closure_minimal inter_subset_left (algebraic_closed hA)
  exact Set.disjoint_left.1 hd ⟨h4 (h2 hy2), hy1⟩ hy2

/-- Propagation holds at every point of an open set where, on each stratum, it is either given or
the cohomology is constant. -/
theorem propagate {P : Set (Set (Space n))} (hP : P.Finite) (hcov : ⋃₀ P = univ)
    (hS : ∀ S ∈ P, Stratum S)
    (hfr : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → (closure S ∩ T).Nonempty → T ⊆ closure S ∧ WhitneyB S T)
    (hdis : P.Pairwise Disjoint) {A : Sys (Space n)} (hA : A.Flab) {Γ : Set (Space n)}
    (hΓ : IsOpen Γ) (h : ∀ S ∈ P, ∀ z ∈ S ∩ Γ,
      A.WeakP S z ∨ ∃ U ∈ 𝓝 z, ∃ E, A.ConstAlong S U E) :
    ∀ S ∈ P, ∀ z ∈ S ∩ Γ, A.WeakP S z ∧ ((∃ U ∈ 𝓝 z, ∃ E, A.ConstAlong S U E) → A.StrongP S z) := by
  have key : ∀ m : ℕ, ∀ S ∈ P, {S' ∈ P | S ⊆ closure S'}.ncard ≤ m → ∀ z ∈ S ∩ Γ,
      A.WeakP S z ∧ ((∃ U ∈ 𝓝 z, ∃ E, A.ConstAlong S U E) → A.StrongP S z) := by
    intro m
    induction m with
    | zero =>
      intro S hSP hm
      have hfin : {S' ∈ P | S ⊆ closure S'}.Finite := hP.subset fun _ h => h.1
      have h0 := (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hm)
      have : S ∈ {S' ∈ P | S ⊆ closure S'} := ⟨hSP, subset_closure⟩
      rw [h0] at this
      exact this.elim
    | succ m ih =>
      intro S hSP hm z hz
      have hst : (∃ U ∈ 𝓝 z, ∃ E, A.ConstAlong S U E) → A.StrongP S z := by
        rintro ⟨U, hU, E, hE⟩
        have hnear : ∀ᶠ z' in 𝓝 z, ∀ S' ∈ P, z' ∈ S' → z ∈ closure S' := by
          have : ∀ S' ∈ P, ∀ᶠ z' in 𝓝 z, z' ∈ S' → z ∈ closure S' := by
            intro S' _
            by_cases h1 : z ∈ closure S'
            · exact Eventually.of_forall fun _ _ => h1
            · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h1] with z' h2 h3
              exact (h2 (subset_closure h3)).elim
          exact (Filter.eventually_all_finite hP).2 this
        have hU' : U ∩ {z' | z' ∈ Γ ∧ ∀ S' ∈ P, z' ∈ S' → z ∈ closure S'} ∈ 𝓝 z :=
          inter_mem hU (inter_mem (hΓ.mem_nhds hz.2) hnear)
        refine strongP_step hP hcov hS hfr hdis hA hSP hz.1 hU' ?_
          ⟨fun i e he z' hz' => hE.closed i e he z' hz'.1,
           fun i z' hz' => hE.surj i z' ⟨hz'.1, hz'.2.1⟩,
           fun i e he z' hz' hb z'' hz'' => hE.inj i e he z' ⟨hz'.1, hz'.2.1⟩ hb z'' ⟨hz''.1, hz''.2.1⟩⟩
        rintro z' ⟨-, hz'Γ, hz'⟩ S' hS'P hne hz'S
        have h1 := (hfr S' hS'P S hSP hne ⟨z, hz' S' hS'P hz'S, hz.1⟩).1
        refine (ih S' hS'P ?_ z' ⟨hz'S, hz'Γ⟩).1
        have hfin : {S' ∈ P | S ⊆ closure S'}.Finite := hP.subset fun _ h => h.1
        have hlt : {S'' ∈ P | S' ⊆ closure S''} ⊂ {S' ∈ P | S ⊆ closure S'} := by
          refine ⟨fun S'' h2 => ⟨h2.1, h1.trans (closure_minimal h2.2 isClosed_closure)⟩, fun h2 => ?_⟩
          have h3 := (h2 ⟨hSP, subset_closure⟩ : S ∈ {S'' ∈ P | S' ⊆ closure S''}).2
          exact stratum_antisymm (hS S hSP) (hS S' hS'P) h1 h3 (hdis hSP hS'P hne.symm)
        have := Set.ncard_lt_ncard hlt hfin
        omega
      refine ⟨?_, hst⟩
      rcases h S hSP z hz with h1 | h1
      · exact h1
      · exact (hst h1).weakP
  exact fun S hSP => key _ S hSP le_rfl

end Propagate

section Transverse
variable {k : Type} [Field k] {n : ℕ} {r : ℂ → Space n → Space n}
  {I K : SheafComplex k (Space n)} {J : SheafComplex k (Space n × ℂ)}

theorem smul_mem_tangent {T : Set (Space n)} {x w : Space n} (h : w ∈ tangentConeAt ℂ T x) (a : ℂ) :
    a • w ∈ tangentConeAt ℂ T x := by
  obtain ⟨α, l, hl, c, d, hd0, hd, hcd⟩ := exists_fun_of_mem_tangentConeAt h
  exact mem_tangentConeAt_of_seq l (fun n => a * c n) d hd0 hd
    (by simpa [mul_smul] using hcd.const_smul a)

/-- The linear part of `z ↦ ℓ (direction j z)`. -/
def linPart (ℓ : Space n →ₗ[ℂ] ℂ) (j : Fin n) : Space n →ₗ[ℂ] ℂ where
  toFun z := ℓ (Function.update z j 0)
  map_add' z w := by
    rw [← map_add]
    congr 1
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  map_smul' c z := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [h]

theorem direction_eq (ℓ : Space n →ₗ[ℂ] ℂ) (j : Fin n) (z : Space n) :
    ℓ (direction j z) = LinearMap.toContinuousLinearMap (linPart ℓ j) z + ℓ (Pi.single j 1) := by
  change _ = ℓ (Function.update z j 0) + _
  rw [← map_add]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp [direction]
  · simp [direction, h]

/-- Exactness of the cone at the points of the strict transform on the exceptional divisor. -/
theorem cone_exAt_transverse {F : SheafComplex k (Space n)} (hF : Bounded F)
    {p : Space n → Space n} (R : Resolution F p I)
    (M : Specialization r I J K) {f : Space n → ℂ} (hA : Act r f)
    (hI : FlabbyAlong I Prod.fst (Cover f)) (hK : FlabbyAlong K Prod.fst (Cover f))
    {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)} {q : Space n → Space n}
    (C : Chart r f j ℓ Y q) (hqc : ContinuousOn q Y) (hp : Continuous p)
    (hpq : ∀ v ∈ Y, p v = blow j (q v))
    (hT : TransverseChart F ℓ j) {x : Space n} (hx : x ∈ intersection j ℓ) :
    (cone M C.base).ExAt x := by
  classical
  obtain ⟨P, ⟨hP, hcov, hdis, hSt, hfr⟩, hT⟩ := hT
  have hSt' : ∀ S ∈ P, Stratum S := fun S h => (hSt S h).1
  have hfl : (cone M C.base).Flab := cone_flab M C.base hI hK
  have hgc : Continuous fun z : Space n => ℓ (direction j z) := by
    simp only [direction_eq]
    fun_prop
  have hgo : IsOpen {z : Space n | ℓ (direction j z) ≠ 0} := isOpen_ne_fun hgc continuous_const
  have hsm : ∀ z, z j = 0 → ℓ (direction j z) ≠ 0 → (cone M C.base).ExAt z :=
    fun z h1 h2 => cone_exAt_smooth M hA hI hK C h1 h2
  have hI0 : ∀ S ∈ P, ∀ z ∈ S, z j ≠ 0 → (ofSheaf I Y q).StrongP S z := by
    intro S hS z hz hzj
    have h1 := propagate hP hcov hSt' hfr hdis (ofSheaf_flab R.flabby C.base.open_Y hqc)
      (Γ := {z | z j ≠ 0}) (isOpen_ne_fun (continuous_apply j) continuous_const)
      (fun S hS z hz => Or.inr (ofSheaf_const hF hp R C hqc hpq (hSt S hS).2 hz.1 hz.2)) S hS z ⟨hz, hzj⟩
    exact h1.2 (ofSheaf_const hF hp R C hqc hpq (hSt S hS).2 hz hzj)
  have hTD : ∀ S ∈ P, ∀ z ∈ S, z j = 0 → S ⊆ exceptional j := by
    intro S hS z hz hzj
    rcases hT S hS with h | h
    · exact (Set.disjoint_left.1 h hz hzj).elim
    · exact h.1
  have hw : ∀ S ∈ P, ∀ z ∈ S, ℓ (direction j z) ≠ 0 → (cone M C.base).WeakP S z := by
    intro S hS z hz hg
    refine (propagate hP hcov hSt' hfr hdis hfl hgo (fun S hS z hz => ?_) S hS z ⟨hz, hg⟩).1
    by_cases hzj : z j = 0
    · refine Or.inr ⟨_, hgo.mem_nhds hz.2, fun _ => ⊥, ?_, ?_, ?_⟩
      · rintro i e he z' -
        rw [AddSubgroup.mem_bot.1 he, map_zero]
        exact AddSubgroup.zero_mem _
      · intro i z' hz' s hs
        refine ⟨0, AddSubgroup.zero_mem _, ?_⟩
        rw [sub_zero]
        exact hsm z' (hTD S hS z hz.1 hzj hz'.1) hz'.2 i s hs
      · rintro i e he z' _ _ z'' _
        rw [AddSubgroup.mem_bot.1 he]
        refine ⟨0, ?_⟩
        rw [map_zero, sub_zero]
        exact AddSubgroup.zero_mem _
    · exact Or.inl (cone_weakP M R.flabby hI C hqc hzj hz.2 (hI0 S hS z hz.1 hzj))
  obtain ⟨T, hTP, hxT⟩ := mem_sUnion.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃₀ P)
  have hTsub := hTD T hTP x hxT hx.1
  obtain ⟨w, hwT, hwne⟩ : ∃ w ∈ tangentConeAt ℂ T x, ℓ (Function.update w j 0) ≠ 0 := by
    rcases hT T hTP with h | h
    · exact (Set.disjoint_left.1 h hxT hx.1).elim
    · exact h.2 x ⟨hxT, hx⟩
  let Φ : Fin 2 → Space n → ℝ :=
    ![fun z => (ℓ (direction j z)).re, fun z => (ℓ (direction j z)).im]
  let L : Space n →L[ℝ] ℂ := (LinearMap.toContinuousLinearMap (linPart ℓ j)).restrictScalars ℝ
  have hg' : ∀ z : Space n, ℓ (direction j z) = L z + ℓ (Pi.single j 1) := direction_eq ℓ j
  have hre : ∀ z, HasFDerivAt (fun z : Space n => (ℓ (direction j z)).re) (Complex.reCLM.comp L) z := by
    intro z
    simp only [hg']
    exact Complex.reCLM.hasFDerivAt.comp z (L.hasFDerivAt.add_const _)
  have him : ∀ z, HasFDerivAt (fun z : Space n => (ℓ (direction j z)).im) (Complex.imCLM.comp L) z := by
    intro z
    simp only [hg']
    exact Complex.imCLM.hasFDerivAt.comp z (L.hasFDerivAt.add_const _)
  have hsmooth : ContDiff ℝ 1 fun z : Space n => ℓ (direction j z) := by
    simp only [hg']
    exact L.contDiff.add contDiff_const
  have hΦ0 : ∀ i, Φ i x = 0 := by
    have := hx.2
    intro i
    fin_cases i <;> simp [Φ, this]
  have hind : Indep T x Φ := by
    intro a ha
    refine ⟨((a 0 + a 1 * Complex.I) / L w) • w, smul_mem_tangent hwT _, ?_⟩
    have e1 : L (((a 0 + a 1 * Complex.I) / L w) • w) = a 0 + a 1 * Complex.I := by
      change LinearMap.toContinuousLinearMap (linPart ℓ j) _ = _
      rw [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ _ hwne
    rw [Fin.sum_univ_two]
    change a 0 * (fderiv ℝ (fun z : Space n => (ℓ (direction j z)).re) x) _ +
      a 1 * (fderiv ℝ (fun z : Space n => (ℓ (direction j z)).im) x) _ ≠ 0
    rw [(hre x).fderiv, (him x).fderiv]
    simp only [ContinuousLinearMap.comp_apply, e1]
    have e2 : Complex.reCLM ((a 0 : ℂ) + a 1 * Complex.I) = a 0 := by simp
    have e3 : Complex.imCLM ((a 0 : ℂ) + a 1 * Complex.I) = a 1 := by simp
    rw [e2, e3]
    intro h
    apply ha
    have h0 : a 0 = 0 := by nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1)]
    have h1 : a 1 = 0 := by nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1)]
    funext i
    fin_cases i
    · exact h0
    · exact h1
  obtain ⟨d, c, hmd, χ, hxs, hχx, hχ, hφ, hTχ, hind2⟩ := exists_tube P hP hSt' hfr hdis hTP hxT Φ
    (fun i => by
      fin_cases i
      · exact (Complex.reCLM.contDiff.comp hsmooth).contDiffAt
      · exact (Complex.imCLM.contDiff.comp hsmooth).contDiffAt) hΦ0 hind
  intro i s hs
  obtain ⟨ε, hε, δ, hδ, htube⟩ := tube_nhds hxs hχx (((cone M C.base).open_N _ _).mem_nhds hs)
  let V : Set (Fin d → ℝ) := univ.pi fun _ => Ioo (-ε) ε
  have hVo : IsOpen V := isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
  have hV : ∀ y ∈ V, ∀ i, |y i| < ε := fun y hy i => abs_lt.2 (hy i (mem_univ i))
  have hz : ∀ z ∈ tube χ V δ, (cone M C.base).d (i+1) s ∈ (cone M C.base).N _ z := by
    rintro z ⟨h5, h6, h7⟩
    have := (htube _ (hV _ h6) _ h7).2
    rwa [Prod.mk.eta, χ.left_inv h5] at this
  let G : Set (Fin d → ℝ) := V ∩ {y | y (Fin.castLE hmd 0) ≠ 0 ∨ y (Fin.castLE hmd 1) ≠ 0}
  have hGo : IsOpen G := hVo.inter ((isOpen_ne_fun (continuous_apply _) continuous_const).union
    (isOpen_ne_fun (continuous_apply _) continuous_const))
  have hGg : ∀ z ∈ χ.source, ((χ z).1 (Fin.castLE hmd 0) ≠ 0 ∨ (χ z).1 (Fin.castLE hmd 1) ≠ 0) ↔
      ℓ (direction j z) ≠ 0 := by
    intro z hz'
    rw [hφ z hz' 0, hφ z hz' 1, ← not_and_or, not_iff_not, Complex.ext_iff]
    rfl
  have hbox : ∀ y ∈ G, ∀ w : Fin c → ℝ, ∑ j, w j ^ 2 < δ → (y, w) ∈ χ.target :=
    fun y hy w hw => (htube y (hV y hy.1) w hw).1
  have hW : ∀ z ∈ χ.source, (χ z).1 ∈ G → 0 < ∑ j, (χ z).2 j ^ 2 → ∑ j, (χ z).2 j ^ 2 < δ →
      ∃ S, (cone M C.base).WeakP S z ∧
        Indep S z (Fin.snoc (α := fun _ => Space n → ℝ) (fun i z => (χ z).1 i)
          (fun z => ∑ j, (χ z).2 j ^ 2)) := by
    intro z h5 h6 h7 h8
    obtain ⟨S, hSP, hzS⟩ := mem_sUnion.1 (hcov.symm ▸ mem_univ z : z ∈ ⋃₀ P)
    have hST : S ≠ T := by
      rintro rfl
      rw [(hTχ z h5).1 hzS] at h7
      simp at h7
    exact ⟨S, hw S hSP z hzS ((hGg z h5).1 h6.2), hind2 S hSP hST z ⟨hzS, h5⟩⟩
  have hgc' : ContinuousOn (fun z => (χ z).1) (tube χ V δ) := fun z hz =>
    (continuous_fst.continuousAt.comp (χ.continuousAt hz.1)).continuousWithinAt
  have hB : ((cone M C.base).push (tube χ V δ) (fun z => (χ z).1)).Flab :=
    Sys.push_flab hfl (tube_open hVo δ) hgc'
  have hex : ∀ y ∈ G, ((cone M C.base).push (tube χ V δ) (fun z => (χ z).1)).ExAt y := by
    intro y hy i' s' hs'
    have h5 := hbox y hy 0 (by simpa using hδ)
    have h7 : (χ (χ.symm (y, 0))).1 = y := by rw [χ.right_inv h5]
    have h6 : χ.symm (y, 0) ∈ tube χ V δ := by
      refine ⟨χ.map_target h5, ?_, ?_⟩
      · rw [χ.right_inv h5]; exact hy.1
      · rw [χ.right_inv h5]; simpa using hδ
    refine tube_bd hfl hχ hGo inter_subset_left hδ hbox hW hy hs' (hsm _ ?_ ?_ i' s' ?_)
    · exact hTsub ((hTχ _ h6.1).2 (by rw [χ.right_inv h5]))
    · rw [← hGg _ h6.1, h7]; exact hy.2
    · refine Sys.push_mem (W := tube χ V δ) (g := fun z => (χ z).1) h6 ?_
      rw [h7]
      exact hs'
  obtain ⟨σ, hσ⟩ := Sys.exact_open hB hex i G Subset.rfl hGo s
    (fun y _ => ⟨univ, univ_mem, fun z hz' _ => hz z hz'⟩)
  have hfin : ∀ z ∈ tube χ V δ, ℓ (direction j z) ≠ 0 →
      s - (cone M C.base).d i σ ∈ (cone M C.base).N _ z := fun z hz' hg =>
    Sys.push_mem (W := tube χ V δ) (g := fun z => (χ z).1) hz'
      (hσ _ ⟨hz'.2.1, (hGg z hz'.1).2 hg⟩)
  have hfv : ∀ c ∈ Cov f Y, ℓ (direction j (q c.1)) ≠ 0 := by
    rintro c ⟨hc, hcY⟩ h
    have h1 : f c.1 = Complex.exp c.2 := hc
    rw [C.func _ hcY, blow, map_smul, h, smul_zero] at h1
    exact Complex.exp_ne_zero _ h1.symm
  refine ⟨σ, tube χ V δ, (tube_open hVo δ).mem_nhds ⟨hxs, ?_, ?_⟩, fun c hc hq => ?_, fun c hc hq => ?_⟩
  · rw [hχx]; exact fun i _ => ⟨by simpa using hε, by simpa using hε⟩
  · rw [hχx]; simpa using hδ
  · obtain ⟨U, hU, h1, -⟩ := hfin _ hq (hfv c hc)
    exact h1 c hc (mem_of_mem_nhds hU)
  · obtain ⟨U, hU, -, h1⟩ := hfin _ hq (by
      have : direction j (scaleNormal j 0 (q c.1)) = direction j (q c.1) := by
        simp [direction, scaleNormal]
      rw [this]
      exact hfv c hc)
    exact h1 c hc (mem_of_mem_nhds hU)

end Transverse

section Master
variable {k : Type} [Field k] {n : ℕ} {r : ℂ → Space n → Space n}
  {I K : SheafComplex k (Space n)} {J : SheafComplex k (Space n × ℂ)}

theorem tw_b_on_mono {I : SheafComplex k (Space n)} {A A' : Set (Space n × ℂ)} (h : A' ⊆ A) {i : ℤ}
    {s : ∀ c : Space n × ℂ, I.V i c.1} (hs : On I Prod.fst A i s) : On I Prod.fst A' i s := by
  intro y hy
  obtain ⟨t, ht, h1⟩ := hs y (h hy)
  exact ⟨t, ht, h1.filter_mono (nhdsWithin_mono _ h)⟩

theorem tw_b_blow (j : Fin n) (ℓ : Space n →ₗ[ℂ] ℂ) (y : Space n) :
    ℓ (blow j y) = y j * ℓ (direction j y) := by
  simp [blow, map_smul, smul_eq_mul]

theorem tw_b_dir (j : Fin n) (t : ℂ) (y : Space n) :
    direction j (scaleNormal j t y) = direction j y := by
  simp [direction, scaleNormal]

theorem tw_b_scale0 (j : Fin n) (t : ℂ) (y : Space n) :
    scaleNormal j 0 (scaleNormal j t y) = scaleNormal j 0 y := by
  simp [scaleNormal]

/-- Orbit representative of a point of the divisor off the strict transform; statements about the
end of this orbit are statements near the point. -/
theorem tw_b_end_nhds {f : Space n → ℂ} (hA : Act r f)
    {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)} {q : Space n → Space n}
    (C : Chart r f j ℓ Y q) {y : Space n} (hyj : y j = 0) (hy : ℓ (direction j y) ≠ 0) :
    ∃ σ ∈ Y, f σ = 1 ∧ scaleNormal j 0 (q σ) = y ∧
      ∀ P : Space n × ℂ → Prop,
        (∀ᶠ p in comap b (𝓝 (σ, 0)), P (a r p, LiftLog f (σ, 0) p)) →
        ∃ W, IsOpen W ∧ y ∈ W ∧ ∀ c ∈ Cov f Y, q c.1 ∈ W → P c := by
  obtain ⟨g, hg⟩ : ∃ g : Space n → ℂ, ∀ v, g v = ℓ (direction j v) := ⟨_, fun _ => rfl⟩
  have hgc : Continuous g := by
    have h1 : Continuous ℓ := ℓ.continuous_of_finiteDimensional
    have h2 : Continuous fun v : Space n => direction j v :=
      continuous_id.update j continuous_const
    have h3 : g = fun v => ℓ (direction j v) := funext hg
    rw [h3]
    exact h1.comp h2
  rw [← hg] at hy
  obtain ⟨σ, hσY, hσ⟩ := C.img (Function.update y j (g y)⁻¹) (by simpa using hy)
  have hfσ : f σ = 1 := by
    have h1 : direction j (Function.update y j (g y)⁻¹) = direction j y := by simp [direction]
    rw [C.func σ hσY, hσ, tw_b_blow, h1, ← hg, Function.update_self]
    exact inv_mul_cancel₀ hy
  refine ⟨σ, hσY, hfσ, ?_, ?_⟩
  · rw [hσ]
    unfold scaleNormal
    rw [zero_mul, Function.update_idem, ← hyj]
    exact Function.update_eq_self _ _
  · intro P hP
    rw [Filter.eventually_comap, nhds_prod_eq, Filter.eventually_prod_iff] at hP
    obtain ⟨pa, ha, pb, hb, hab⟩ := hP
    have hN : ∀ᶠ z in 𝓝 (q σ), ∃ v, v ∈ Y ∧ pa v ∧ q v = z := by
      have := C.opn σ hσY (image_mem_map (inter_mem (C.base.open_Y.mem_nhds hσY) ha))
      filter_upwards [this] with z hz
      obtain ⟨v, ⟨h1, h2⟩, h3⟩ := hz
      exact ⟨v, h1, h2, h3⟩
    rw [hσ] at hN
    have hc1 : Tendsto (fun v : Space n => Function.update v j (g v)⁻¹) (𝓝 y)
        (𝓝 (Function.update y j (g y)⁻¹)) :=
      continuousAt_id.update j (hgc.continuousAt.inv₀ hy)
    have hc2 : Tendsto (fun v : Space n => v j * g v) (𝓝 y) (𝓝 0) := by
      have h1 : Continuous fun v : Space n => v j * g v := (continuous_apply j).mul hgc
      have h2 := h1.tendsto y
      simpa [hyj] using h2
    obtain ⟨W, hW1, hW2, hW3⟩ := eventually_nhds_iff.1 ((hc1.eventually hN).and (hc2.eventually hb))
    refine ⟨W, hW2, hW3, ?_⟩
    rintro ⟨v, w⟩ ⟨hcf, hvY⟩ hqW
    obtain ⟨⟨v', hv'Y, hpa, hqv'⟩, hpb⟩ := hW1 _ hqW
    have hcf' : f v = Complex.exp w := hcf
    have hvY' : v ∈ Y := hvY
    have hfv : f v = (q v) j * g (q v) := by rw [C.func v hvY', tw_b_blow, hg]
    have hne : Complex.exp (-w) ≠ 0 := Complex.exp_ne_zero _
    have hv'' : v' = r (Complex.exp (-w)) v := by
      apply C.inj hv'Y (C.base.inv_Y _ hne v hvY')
      rw [hqv', C.equi _ hne v hvY']
      unfold scaleNormal
      have h1 : q v j * g (q v) ≠ 0 := by
        rw [← hfv, hcf']; exact Complex.exp_ne_zero _
      have h2 := left_ne_zero_of_mul h1
      have h3 := right_ne_zero_of_mul h1
      have h4 : (g (q v))⁻¹ = Complex.exp (-w) * q v j := by
        rw [Complex.exp_neg, ← hcf', hfv]
        field_simp
      exact congrArg (Function.update (q v) j) h4
    have hfv' : f v' = 1 := by
      rw [hv'', C.base.hom, hcf', ← Complex.exp_add]; simp
    have key := hab hpa (y := Complex.exp w) (by rw [← hcf', hfv]; exact hpb) (v', w) rfl
    have e1 : a r (v', w) = v := by
      change r (Complex.exp w) v' = v
      rw [hv'', hA.act, ← Complex.exp_add]; simp [hA.one]
    have e2 : LiftLog f (σ, 0) (v', w) = w := by
      unfold LiftLog; simp [hfσ, hfv']
    rw [e1, e2] at key
    exact key

/-- The points of `Y` whose orbit ends in `W`. -/
def tw_b_O (f : Space n → ℂ) (j : Fin n) (Y : Set (Space n)) (q : Space n → Space n)
    (W : Set (Space n)) : Set (Space n) :=
  {v | v ∈ Y ∧ f v ≠ 0 ∧ scaleNormal j 0 (q v) ∈ W}

theorem tw_b_O_open {f : Space n → ℂ} {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)}
    {q : Space n → Space n} (C : Chart r f j ℓ Y q) {W : Set (Space n)} (hW : IsOpen W) :
    IsOpen (tw_b_O f j Y q W) := by
  rw [isOpen_iff_mem_nhds]
  rintro v ⟨h1, h2, h3⟩
  filter_upwards [C.base.open_Y.mem_nhds h1, C.base.cont_f.continuousAt.eventually_ne h2,
    (C.base.cont_q' v h1 h2).eventually (hW.mem_nhds h3)] with z a1 a2 a3
  exact ⟨a1, a2, a3⟩

theorem tw_b_end_of_nhds {f : Space n → ℂ} {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)}
    {q : Space n → Space n} (C : Chart r f j ℓ Y q) {W : Set (Space n)} (hW : IsOpen W)
    (P : Space n × ℂ → Prop) (h : ∀ c ∈ Cov f Y, q c.1 ∈ W → P c) :
    ∀ σ ∈ tw_b_O f j Y q W ∩ {v | f v = 1},
      ∀ᶠ p in comap b (𝓝 (σ, 0)), P (a r p, LiftLog f (σ, 0) p) := by
  rintro σ ⟨⟨h1, h2, h3⟩, h4⟩
  have h5 := (C.base.lim σ h1 h2).eventually (hW.mem_nhds h3)
  have h6 : ∀ᶠ p in comap b (𝓝 (σ, (0:ℂ))), p.1 ∈ Y ∧ f p.1 ≠ 0 := by
    have h7 : ∀ᶠ z in 𝓝 (σ, (0:ℂ)), z.1 ∈ Y ∧ f z.1 ≠ 0 :=
      (continuousAt_fst.eventually (C.base.open_Y.mem_nhds h1)).and
        (continuousAt_fst.eventually (C.base.cont_f.continuousAt.eventually_ne h2))
    exact tendsto_comap.eventually h7
  filter_upwards [h5, h6] with p h7 h8
  refine h _ ⟨?_, C.base.inv_Y _ (Complex.exp_ne_zero _) _ h8.1⟩ h7
  have h4' : f σ = 1 := h4
  change f (r (Complex.exp p.2) p.1) = Complex.exp (0 + Complex.log (f p.1 / f σ) + p.2)
  rw [C.base.hom, h4', zero_add, div_one, Complex.exp_add, Complex.exp_log h8.2, mul_comm]

/-- `S s` vanishes at the points whose orbit ends where `s` vanishes. -/
theorem tw_b_transfer_zero (M : Specialization r I J K) {f : Space n → ℂ} (hA : Act r f)
    {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)} {q : Space n → Space n}
    (C : Chart r f j ℓ Y q) {W : Set (Space n)} {i : ℤ} {s : ∀ c : Space n × ℂ, I.V i c.1}
    (hs : On I Prod.fst (Cov f Y) i s)
    (h : ∀ v ∈ tw_b_O f j Y q W ∩ {v | f v = 1},
      ∀ᶠ p in comap b (𝓝 (v, 0)), s (a r p, LiftLog f (v, 0) p) = 0) :
    ∀ c ∈ Cov f Y, scaleNormal j 0 (q c.1) ∈ W → Transfer M (LiftLog f) i s c = 0 := by
  intro c hc hcW
  have h1 : f c.1 = (q c.1) j * ℓ (direction j (q c.1)) := by rw [C.func _ hc.2, tw_b_blow]
  have h2 : f c.1 ≠ 0 := by
    have h3 : f c.1 = Complex.exp c.2 := hc.1
    rw [h3]; exact Complex.exp_ne_zero _
  obtain ⟨σ, hσY, hfσ, hσ, hP⟩ := tw_b_end_nhds hA C (y := scaleNormal j 0 (q c.1))
    (by simp [scaleNormal]) (by rw [tw_b_dir]; rw [h1] at h2; exact right_ne_zero_of_mul h2)
  obtain ⟨W', hW', hyW', h3⟩ := hP (fun c => s c = 0)
    (h σ ⟨⟨hσY, by rw [hfσ]; exact one_ne_zero, by rw [hσ]; exact hcW⟩, hfσ⟩)
  exact transfer_local M C.base i s hs W' hW' h3 c hc hyW'

theorem tw_b_Wh {f : Space n → ℂ} (hA : Act r f)
    {j : Fin n} {ℓ : Space n →ₗ[ℂ] ℂ} {Y : Set (Space n)} {q : Space n → Space n}
    (C : Chart r f j ℓ Y q) {W : Set (Space n)} {h : Space n → EReal} {c : Space n × ℂ} :
    c ∈ Wh r f (tw_b_O f j Y q W ∩ {v | f v = 1}) h ↔
      c ∈ Cov f Y ∧ scaleNormal j 0 (q c.1) ∈ W ∧ (c.2.re : EReal) < h (r (f c.1)⁻¹ c.1) := by
  have hne : c ∈ Cover f → f c.1 ≠ 0 := by
    intro hc
    have h3 : f c.1 = Complex.exp c.2 := hc
    rw [h3]; exact Complex.exp_ne_zero _
  constructor
  · rintro ⟨hc, ⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    have h0 := hne hc
    have hY : c.1 ∈ Y := by
      have h6 := C.base.inv_Y _ h0 _ h1
      rwa [hA.act, mul_inv_cancel₀ h0, hA.one] at h6
    refine ⟨⟨hc, hY⟩, ?_, h5⟩
    rwa [C.equi _ (inv_ne_zero h0) _ hY, tw_b_scale0] at h3
  · rintro ⟨⟨hc, hY⟩, h3, h5⟩
    have h0 := hne hc
    have h6 : f (r (f c.1)⁻¹ c.1) = 1 := by rw [hA.hom, inv_mul_cancel₀ h0]
    refine ⟨hc, ⟨⟨C.base.inv_Y _ (inv_ne_zero h0) _ hY, by rw [h6]; exact one_ne_zero, ?_⟩, h6⟩, h5⟩
    rwa [C.equi _ (inv_ne_zero h0) _ hY, tw_b_scale0]

/-- Exactness of the cone at a point, written out. -/
theorem tw_b_exAt_iff (M : Specialization r I J K) {f : Space n → ℂ} {Y : Set (Space n)}
    {q q' : Space n → Space n} (hB : Base r f Y q q') {x : Space n} :
    (cone M hB).ExAt x ↔ ∀ (i : ℤ) (s : ∀ c : Space n × ℂ, I.V (i+1+1) c.1)
      (t : ∀ c : Space n × ℂ, K.V (i+1) c.1), On I Prod.fst (Cov f Y) (i+1+1) s →
      On K Prod.fst (Cov f Y) (i+1) t →
      (∃ W, IsOpen W ∧ x ∈ W ∧ (∀ c ∈ Cov f Y, q c.1 ∈ W → I.d (i+1+1) c.1 (s c) = 0) ∧
        ∀ c ∈ Cov f Y, q' c.1 ∈ W →
          Transfer M (LiftLog f) (i+1+1) s c + K.d (i+1) c.1 (t c) = 0) →
      ∃ (s₁ : ∀ c : Space n × ℂ, I.V (i+1) c.1) (t₁ : ∀ c : Space n × ℂ, K.V i c.1),
        On I Prod.fst (Cov f Y) (i+1) s₁ ∧ On K Prod.fst (Cov f Y) i t₁ ∧
        ∃ W, IsOpen W ∧ x ∈ W ∧
          (∀ c ∈ Cov f Y, q c.1 ∈ W → s c = -I.d (i+1) c.1 (s₁ c)) ∧
          ∀ c ∈ Cov f Y, q' c.1 ∈ W →
            t c = Transfer M (LiftLog f) (i+1) s₁ c + K.d i c.1 (t₁ c) := by
  constructor
  · rintro h i s t hs ht ⟨W, hW, hxW, h1, h2⟩
    obtain ⟨⟨⟨s₁, hs₁⟩, ⟨t₁, ht₁⟩⟩, U, hU, h3, h4⟩ := h i (⟨s, hs⟩, ⟨t, ht⟩)
      ⟨W, hW.mem_nhds hxW, fun c hc hcW => neg_eq_zero.2 (h1 c hc hcW),
        fun c hc hcW => (if_pos hc).trans (h2 c hc hcW)⟩
    obtain ⟨W', hWU, hW', hxW'⟩ := mem_nhds_iff.1 hU
    refine ⟨s₁, t₁, hs₁, ht₁, W', hW', hxW', fun c hc hcW => ?_, fun c hc hcW => ?_⟩
    · exact sub_eq_zero.1 (h3 c hc (hWU hcW))
    · exact (sub_eq_zero.1 (h4 c hc (hWU hcW))).trans (if_pos hc)
  · rintro h i ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ ⟨U, hU, h1, h2⟩
    obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.1 hU
    obtain ⟨s₁, t₁, hs₁, ht₁, W', hW', hxW', h3, h4⟩ := h i s t hs ht
      ⟨W, hW, hxW, fun c hc hcW => neg_eq_zero.1 (h1 c hc (hWU hcW)),
        fun c hc hcW => (if_pos hc).symm.trans (h2 c hc (hWU hcW))⟩
    refine ⟨(⟨s₁, hs₁⟩, ⟨t₁, ht₁⟩), W', hW'.mem_nhds hxW', fun c hc hcW => ?_, fun c hc hcW => ?_⟩
    · exact sub_eq_zero.2 (h3 c hc hcW)
    · exact sub_eq_zero.2 ((h4 c hc hcW).trans (if_pos hc).symm)

/-- Germs on the cover near the fibre over `x`. -/
theorem tw_b_ev_iff {f : Space n → ℂ} {x : Space n} {P : Space n × ℂ → Prop} :
    (∀ᶠ c in comap Prod.fst (𝓝 x) ⊓ 𝓟 (Cover f), P c) ↔
      ∃ ε > 0, ∀ c ∈ Cover f, c.1 ∈ Metric.ball x ε → P c := by
  rw [eventually_inf_principal, eventually_comap]
  constructor
  · intro h
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 h
    exact ⟨ε, hε, fun c hc hcU => h1 c.1 hcU c rfl hc⟩
  · rintro ⟨ε, hε, h⟩
    filter_upwards [Metric.ball_mem_nhds x hε] with v hv c hc hcc
    exact h c hcc (hc ▸ hv)

/-- The blow-up chart itself, with `Y` everything and `q` the identity. -/
theorem tw_b_act (ℓ : Space n →ₗ[ℂ] ℂ) (j : Fin n) :
    Act (scaleNormal j) (fun x : Space n => ℓ (blow j x)) where
  cont_r := by
    unfold scaleNormal
    exact continuous_snd.update j (continuous_fst.mul ((continuous_apply j).comp continuous_snd))
  cont_f := by
    have hℓ : Continuous ℓ := ℓ.continuous_of_finiteDimensional
    have hbl : Continuous (blow j : Space n → Space n) := by
      unfold blow direction
      exact (continuous_apply j).smul (continuous_id.update j continuous_const)
    exact hℓ.comp hbl
  hom := by
    intro t v
    simp only [tw_b_blow, tw_b_dir]
    simp [scaleNormal, mul_assoc]
  act := by intro s t v; simp [scaleNormal, mul_assoc]
  one := by intro v; simp [scaleNormal]

theorem tw_b_chart (ℓ : Space n →ₗ[ℂ] ℂ) (j : Fin n) :
    Chart (scaleNormal j) (fun x : Space n => ℓ (blow j x)) j ℓ univ id where
  base :=
    { cont_r := (tw_b_act ℓ j).cont_r
      cont_f := (tw_b_act ℓ j).cont_f
      hom := (tw_b_act ℓ j).hom
      open_Y := isOpen_univ
      inv_Y := fun _ _ _ _ => mem_univ _
      cont_q := fun _ _ _ => continuousAt_id
      cont_q' := fun v _ _ =>
        ((tw_b_act ℓ j).cont_r.comp (continuous_const.prodMk continuous_id)).continuousAt
      lim := by
        intro v _ _
        have h1 : Continuous fun z : Space n × ℂ => scaleNormal j z.2 z.1 :=
          (tw_b_act ℓ j).cont_r.comp (continuous_snd.prodMk continuous_fst)
        exact (h1.tendsto (v, 0)).comp tendsto_comap }
  inj := injOn_id _
  opn := fun v _ => by rw [Filter.map_id]; exact le_rfl
  img := fun x _ => ⟨x, mem_univ _, rfl⟩
  equi := fun _ _ _ _ => rfl
  func := fun _ _ => rfl

/-- The polydisc is cut out of the union of orbits by a bound on `Re w`. -/
theorem tw_b_polydisc (ℓ : Space n →ₗ[ℂ] ℂ) (j : Fin n) {x : Space n} (hxj : x j = 0) {ε : ℝ}
    (hε : 0 < ε) {c : Space n × ℂ} :
    c ∈ Wh (scaleNormal j) (fun x : Space n => ℓ (blow j x))
        (tw_b_O (fun x : Space n => ℓ (blow j x)) j univ id (Metric.ball x ε) ∩
          {v | ℓ (blow j v) = 1}) (fun σ => ((Real.log (ε / ‖σ j‖) : ℝ) : EReal)) ↔
      c ∈ Cover (fun x : Space n => ℓ (blow j x)) ∧ c.1 ∈ Metric.ball x ε := by
  rw [tw_b_Wh (tw_b_act ℓ j) (tw_b_chart ℓ j)]
  have key : c ∈ Cover (fun x : Space n => ℓ (blow j x)) →
      ((c.2.re : EReal) < ((Real.log (ε / ‖(scaleNormal j (ℓ (blow j c.1))⁻¹ c.1) j‖) : ℝ) : EReal) ↔
        ‖c.1 j‖ < ε) := by
    intro hc
    have h1 : ℓ (blow j c.1) = Complex.exp c.2 := hc
    have h2 : c.1 j ≠ 0 := by
      intro h3
      rw [tw_b_blow, h3, zero_mul] at h1
      exact Complex.exp_ne_zero _ h1.symm
    have h3 : 0 < ‖c.1 j‖ := norm_pos_iff.2 h2
    have h4 : ‖(scaleNormal j (ℓ (blow j c.1))⁻¹ c.1) j‖ = (Real.exp c.2.re)⁻¹ * ‖c.1 j‖ := by
      simp only [scaleNormal, Function.update_self]
      rw [h1, norm_mul, norm_inv, Complex.norm_exp]
    rw [EReal.coe_lt_coe_iff, h4, Real.lt_log_iff_exp_lt (by positivity),
      lt_div_iff₀ (by positivity), mul_inv_cancel_left₀ (Real.exp_pos _).ne']
  have hb : c.1 ∈ Metric.ball x ε ↔
      scaleNormal j 0 (id c.1) ∈ Metric.ball x ε ∧ ‖c.1 j‖ < ε := by
    rw [Metric.mem_ball, Metric.mem_ball, dist_pi_lt_iff hε, dist_pi_lt_iff hε]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa [hxj] using h j⟩
      by_cases hi : i = j
      · subst hi; simp [scaleNormal, hxj, hε]
      · simpa [scaleNormal, Function.update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = j
      · subst hi; simpa [hxj] using h2
      · simpa [scaleNormal, Function.update_of_ne hi] using h1 i
  constructor
  · rintro ⟨⟨h1, -⟩, h2, h3⟩
    exact ⟨h1, hb.2 ⟨h2, (key h1).1 h3⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, mem_univ _⟩, (hb.1 h2).1, (key h1).2 (hb.1 h2).2⟩

theorem tw_b_h_cont (ℓ : Space n →ₗ[ℂ] ℂ) (j : Fin n) {ε : ℝ} (hε : 0 < ε) (O : Set (Space n)) :
    ContinuousOn (fun σ : Space n => ((Real.log (ε / ‖σ j‖) : ℝ) : EReal))
      (O ∩ {v | ℓ (blow j v) = 1}) := by
  rintro σ ⟨-, hσ⟩
  have h1 : σ j ≠ 0 := by
    intro h3
    have hσ' : ℓ (blow j σ) = 1 := hσ
    rw [tw_b_blow, h3, zero_mul] at hσ'
    exact zero_ne_one hσ'
  have h2 : 0 < ‖σ j‖ := norm_pos_iff.2 h1
  apply ContinuousAt.continuousWithinAt
  apply continuous_coe_real_ereal.continuousAt.comp
  apply ContinuousAt.log
  · exact continuousAt_const.div (continuous_apply j).norm.continuousAt h2.ne'
  · positivity

theorem part_two {F : SheafComplex k (Space n)} (hF : Bounded F) (ℓ : Space n →ₗ[ℂ] ℂ) (j : Fin n)
    (hT : TransverseChart F ℓ j) :
    Compare F (blow j) (scaleNormal j) (fun x => ℓ (blow j x)) (intersection j ℓ) True := by
  have hA := tw_b_act ℓ j
  have C := tw_b_chart ℓ j
  have hbl : Continuous (blow j : Space n → Space n) := by
    unfold blow direction
    exact (continuous_apply j).smul (continuous_id.update j continuous_const)
  have h0 : ∀ x ∈ intersection j ℓ, scaleNormal j 0 x = x := by
    rintro x ⟨hx, -⟩
    unfold scaleNormal
    rw [zero_mul, ← hx]
    exact Function.update_eq_self _ _
  obtain ⟨I, K, J, R, M, hI, hK, hcmp⟩ := exists_models F (blow j) hbl (scaleNormal j) hA.cont_r
    (fun x => ℓ (blow j x)) hA.cont_f hA.hom (intersection j ℓ) h0
  refine ⟨I, K, J, R, M, hI, hK, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hcmp x hx
  refine ⟨h1, h2, h3, fun _ => ⟨⟨h2, ?_⟩, slice_quasi M (Or.inr ⟨j, fun _ _ => rfl⟩) R.flabby (h0 x hx) h1⟩⟩
  have hE := (tw_b_exAt_iff M C.base).1
    (cone_exAt_transverse hF R M hA hI hK C continuousOn_id hbl (fun _ _ => rfl) hT hx)
  have hxj : x j = 0 := hx.1
  have hx0 : scaleNormal j 0 x = x := h0 x hx
  obtain ⟨f, hf⟩ : ∃ f : Space n → ℂ, f = fun x => ℓ (blow j x) := ⟨_, rfl⟩
  have hsub : Cov (fun x => ℓ (blow j x)) univ ⊆ Cover (fun x => ℓ (blow j x)) := fun c hc => hc.1
  -- comparison of `S` on a local section and on its extension
  have hTr : ∀ (i : ℤ) (s s' : ∀ c : Space n × ℂ, I.V i c.1) (U : Set (Space n)), U ∈ 𝓝 x →
      IsOpen U → On I Prod.fst (Cover (fun x => ℓ (blow j x)) ∩ Prod.fst ⁻¹' U) i s →
      On I Prod.fst (Cover (fun x => ℓ (blow j x))) i s' →
      (∀ c ∈ Cover (fun x => ℓ (blow j x)) ∩ Prod.fst ⁻¹' U, s' c = s c) →
      ∃ ε > 0, ∀ c ∈ Cover (fun x => ℓ (blow j x)), c.1 ∈ Metric.ball x ε →
        Transfer M (LiftLog fun x => ℓ (blow j x)) i s c =
          Transfer M (LiftLog fun x => ℓ (blow j x)) i s' c := by
    intro i s s' U hU hUo hs hs' hss
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
    have h4 := (h2 i (s - s') ⟨U, hU, hUo, (secOn I _ i).sub_mem hs
      (tw_b_on_mono inter_subset_left hs')⟩).2.1 (tw_b_ev_iff.2 ⟨δ, hδ, fun c hc hcU => by
        change s c - s' c = 0
        rw [hss c ⟨hc, hδU hcU⟩]
        exact sub_self (s c)⟩)
    obtain ⟨ε, hε, h5⟩ := tw_b_ev_iff.1 h4
    refine ⟨ε, hε, fun c hc hcU => ?_⟩
    have h6 : Transfer M (LiftLog fun x => ℓ (blow j x)) i (s - s') c = 0 := h5 c hc hcU
    rw [map_sub] at h6
    exact sub_eq_zero.1 h6
  intro i
  constructor
  · rintro (s : ∀ c : Space n × ℂ, I.V (i+1) c.1) ⟨⟨U₁, hU₁, hU₁o, hs⟩, hcl⟩
      ⟨(t : ∀ c : Space n × ℂ, K.V i c.1), ⟨U₂, hU₂, hU₂o, ht⟩, hst⟩
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by ring⟩
    obtain ⟨s', hs', hss⟩ := hI (i+1+1) (Prod.fst ⁻¹' U₁) (hU₁o.preimage continuous_fst) s hs
    obtain ⟨ε₁, hε₁, e1⟩ := hTr _ s s' U₁ hU₁ hU₁o hs hs' hss
    obtain ⟨ε₂, hε₂, e2⟩ := tw_b_ev_iff.1 hcl
    obtain ⟨ε₃, hε₃, e3⟩ := tw_b_ev_iff.1 hst
    obtain ⟨ε₄, hε₄, e4⟩ := Metric.mem_nhds_iff.1 (inter_mem hU₁ hU₂)
    obtain ⟨ε, hε, l1, l2, l3, l4⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ :=
      ⟨min (min ε₁ ε₂) (min ε₃ ε₄), by positivity, by simp, by simp, by simp, by simp⟩
    have hW : IsOpen (Metric.ball x ε) := Metric.isOpen_ball
    have hs'C := tw_b_on_mono hsub hs'
    have hds' : ∀ c ∈ Cov (fun x => ℓ (blow j x)) univ, id c.1 ∈ Metric.ball x ε →
        I.d (i+1+1) c.1 (s' c) = 0 := by
      intro c hc hcW
      rw [hss c ⟨hc.1, (e4 (Metric.ball_subset_ball l4 hcW)).1⟩]
      exact e2 c hc.1 (Metric.ball_subset_ball l2 hcW)
    have hst' : ∀ c ∈ Cover (fun x => ℓ (blow j x)), c.1 ∈ Metric.ball x ε →
        Transfer M (LiftLog fun x => ℓ (blow j x)) (i+1+1) s' c = K.d (i+1) c.1 (t c) := by
      intro c hc hcW
      rw [← e1 c hc (Metric.ball_subset_ball l1 hcW)]
      exact (e3 c hc (Metric.ball_subset_ball l3 hcW)).symm
    have hend := tw_b_end_of_nhds C hW (fun c => I.d (i+1+1) c.1 (s' c) = 0) hds'
    have htW : On K Prod.fst (Wh (scaleNormal j) (fun x : Space n => ℓ (blow j x))
        (tw_b_O (fun x : Space n => ℓ (blow j x)) j univ id (Metric.ball x ε) ∩
          {v | ℓ (blow j v) = 1}) (fun σ => ((Real.log (ε / ‖σ j‖) : ℝ) : EReal))) (i+1) t :=
      tw_b_on_mono (fun c hc => by
        obtain ⟨h4, h5⟩ := (tw_b_polydisc ℓ j hxj hε).1 hc
        exact ⟨h4, (e4 (Metric.ball_subset_ball l4 h5)).2⟩) ht
    obtain ⟨σ₁, hσ₁, hsσ⟩ := master_inj M hA hI hK _ (tw_b_O_open C hW)
      (fun σ => ((Real.log (ε / ‖σ j‖) : ℝ) : EReal)) (tw_b_h_cont ℓ j hε _)
      (fun _ _ => EReal.bot_lt_coe _) (i+1) s' hs' hend t htW (by
        intro c hc
        obtain ⟨h4, h5⟩ := (tw_b_polydisc ℓ j hxj hε).1 hc
        exact hst' c h4 h5)
    have hσC := tw_b_on_mono hsub hσ₁
    have hS : ∀ c ∈ Cov (fun x => ℓ (blow j x)) univ,
        scaleNormal j 0 (id c.1) ∈ Metric.ball x ε →
        Transfer M (LiftLog fun x => ℓ (blow j x)) (i+1+1) s' c =
          K.d (i+1) c.1 (Transfer M (LiftLog fun x => ℓ (blow j x)) (i+1) σ₁ c) := by
      intro c hc hcW
      have h5 := tw_b_transfer_zero M hA C (W := Metric.ball x ε)
        (s := s' - fun c => I.d (i+1) c.1 (σ₁ c))
        ((secOn I _ (i+1+1)).sub_mem hs'C (secOn_d I _ _ _ hσC))
        (fun v hv => by
          filter_upwards [hsσ v hv] with p hp
          rw [Pi.sub_apply, hp, sub_self]) c hc hcW
      rw [map_sub, Pi.sub_apply, sub_eq_zero] at h5
      rw [(transfer_on M C.base (i+1) σ₁ hσC).2 c hc]
      exact h5
    obtain ⟨s₁, hs₁, hs₁c, τ, hτ, hτ1⟩ := master_surj M hA hI hK _ (tw_b_O_open C hW)
      (fun σ => ((Real.log (ε / ‖σ j‖) : ℝ) : EReal)) (tw_b_h_cont ℓ j hε _)
      (fun _ _ => EReal.bot_lt_coe _) i
      (t - Transfer M (LiftLog fun x => ℓ (blow j x)) (i+1) σ₁)
      ((secOn K _ (i+1)).sub_mem htW (tw_b_on_mono (fun c hc => ((tw_b_Wh hA C).1 hc).1)
        (transfer_on M C.base (i+1) σ₁ hσC).1)) (by
        intro c hc
        obtain ⟨h4, h5⟩ := (tw_b_polydisc ℓ j hxj hε).1 hc
        obtain ⟨h6, h7, -⟩ := (tw_b_Wh hA C).1 hc
        rw [Pi.sub_apply, map_sub, ← hS c h6 h7, hst' c h4 h5, sub_self])
    have hs₁C := tw_b_on_mono hsub hs₁
    have hS₁ : ∀ c ∈ Cov (fun x => ℓ (blow j x)) univ,
        scaleNormal j 0 (id c.1) ∈ Metric.ball x ε →
        K.d (i+1) c.1 (Transfer M (LiftLog fun x => ℓ (blow j x)) (i+1) s₁ c) = 0 := by
      intro c hc hcW
      rw [(transfer_on M C.base (i+1) s₁ hs₁C).2 c hc]
      exact tw_b_transfer_zero M hA C (W := Metric.ball x ε)
        (s := fun c => I.d (i+1) c.1 (s₁ c)) (secOn_d I _ _ _ hs₁C) hs₁c c hc hcW
    have hsum := (secOn I (Cov (fun x => ℓ (blow j x)) univ) (i+1)).add_mem hσC hs₁C
    obtain ⟨σ₂, t₂, hσ₂, ht₂, W, hWo, hxW, e5, -⟩ := hE i s'
      (-Transfer M (LiftLog fun x => ℓ (blow j x)) (i+1) (σ₁ + s₁)) hs'C
      ((secOn K _ (i+1)).neg_mem (transfer_on M C.base (i+1) _ hsum).1)
      ⟨Metric.ball x ε, hW, Metric.mem_ball_self hε, hds', by
        intro c hc hcW
        rw [Pi.neg_apply, map_neg, map_add, Pi.add_apply, map_add, hS₁ c hc hcW, add_zero,
          ← hS c hc hcW, add_neg_cancel]⟩
    obtain ⟨ε₅, hε₅, e6⟩ := Metric.isOpen_iff.1 hWo x hxW
    refine ⟨-σ₂, ⟨univ, univ_mem, isOpen_univ, (secOn I _ (i+1)).neg_mem hσ₂⟩,
      tw_b_ev_iff.2 ⟨min ε ε₅, by positivity, fun c hc hcW => ?_⟩⟩
    have hc1 : c.1 ∈ Metric.ball x ε := Metric.ball_subset_ball (min_le_left _ _) hcW
    have hc2 : c.1 ∈ W := e6 (Metric.ball_subset_ball (min_le_right _ _) hcW)
    have h4 := e5 c ⟨hc, mem_univ _⟩ hc2
    rw [hss c ⟨hc, (e4 (Metric.ball_subset_ball l4 hc1)).1⟩] at h4
    rw [h4]
    exact map_neg (I.d (i+1) c.1) (σ₂ c)
  · rintro (t : ∀ c : Space n × ℂ, K.V (i+1) c.1) ⟨⟨U, hU, hUo, ht⟩, hcl⟩
    obtain ⟨ε₂, hε₂, e2⟩ := tw_b_ev_iff.1 hcl
    obtain ⟨ε₄, hε₄, e4⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨ε, hε, l2, l4⟩ : ∃ ε > 0, ε ≤ ε₂ ∧ ε ≤ ε₄ :=
      ⟨min ε₂ ε₄, by positivity, by simp, by simp⟩
    have hW : IsOpen (Metric.ball x ε) := Metric.isOpen_ball
    obtain ⟨s₁, hs₁, hs₁c, τ, hτ, hτ1⟩ := master_surj M hA hI hK _ (tw_b_O_open C hW)
      (fun σ => ((Real.log (ε / ‖σ j‖) : ℝ) : EReal)) (tw_b_h_cont ℓ j hε _)
      (fun _ _ => EReal.bot_lt_coe _) i t
      (tw_b_on_mono (fun c hc => by
        obtain ⟨h4, h5⟩ := (tw_b_polydisc ℓ j hxj hε).1 hc
        exact ⟨h4, e4 (Metric.ball_subset_ball l4 h5)⟩) ht) (by
        intro c hc
        obtain ⟨h4, h5⟩ := (tw_b_polydisc ℓ j hxj hε).1 hc
        exact e2 c h4 (Metric.ball_subset_ball l2 h5))
    have hs₁C := tw_b_on_mono hsub hs₁
    obtain ⟨s, τ', hs, hτ', W, hWo, hxW, e5, e6⟩ := hE i 0
      (Transfer M (LiftLog fun x => ℓ (blow j x)) (i+1) s₁) (secOn I _ (i+1+1)).zero_mem
      (transfer_on M C.base (i+1) s₁ hs₁C).1
      ⟨Metric.ball x ε, hW, Metric.mem_ball_self hε, fun c _ _ => map_zero _, by
        intro c hc hcW
        rw [map_zero, Pi.zero_apply, zero_add, (transfer_on M C.base (i+1) s₁ hs₁C).2 c hc]
        exact tw_b_transfer_zero M hA C (W := Metric.ball x ε)
          (s := fun c => I.d (i+1) c.1 (s₁ c)) (secOn_d I _ _ _ hs₁C) hs₁c c hc hcW⟩
    obtain ⟨ε₅, hε₅, e7⟩ := Metric.isOpen_iff.1 (hWo.inter (hWo.preimage
      (hA.cont_r.comp (continuous_const.prodMk continuous_id) :
        Continuous fun v : Space n => scaleNormal j 0 v))) x ⟨hxW, by
          change scaleNormal j 0 x ∈ W
          rw [hx0]; exact hxW⟩
    refine ⟨s, ⟨⟨univ, univ_mem, isOpen_univ, hs⟩,
      tw_b_ev_iff.2 ⟨ε₅, hε₅, fun c hc hcW => ?_⟩⟩, τ + τ', ⟨Metric.ball x ε,
        Metric.ball_mem_nhds x hε, hW, (secOn K _ i).add_mem
          (tw_b_on_mono (fun c hc => (tw_b_polydisc ℓ j hxj hε).2 hc) hτ)
          (tw_b_on_mono (fun c hc => (⟨hc.1, mem_univ _⟩ :
            c ∈ Cov (fun x => ℓ (blow j x)) univ)) hτ')⟩,
      tw_b_ev_iff.2 ⟨min ε ε₅, by positivity, fun c hc hcW => ?_⟩⟩
    · exact neg_eq_zero.1 (e5 c ⟨hc, mem_univ _⟩ (e7 hcW).1).symm
    · have hc1 : c.1 ∈ Metric.ball x ε := Metric.ball_subset_ball (min_le_left _ _) hcW
      have hc2 := e7 (Metric.ball_subset_ball (min_le_right _ _) hcW)
      have h4 := hτ1 c ((tw_b_polydisc ℓ j hxj hε).2 ⟨hc, hc1⟩)
      have h5 := e6 c ⟨hc, mem_univ _⟩ hc2.2
      change K.d i c.1 (τ c + τ' c) =
        t c - Transfer M (LiftLog fun x => ℓ (blow j x)) (i+1) s c
      rw [map_add, ← h4, h5]
      abel

/-- The dilation action. -/
abbrev on_r (n : ℕ) : ℂ → Space n → Space n := fun t v => t • v

theorem on_act (ℓ : Space n →ₗ[ℂ] ℂ) : Act (on_r n) ℓ where
  cont_r := continuous_fst.smul continuous_snd
  cont_f := ℓ.continuous_of_finiteDimensional
  hom t v := by simp [on_r]
  act s t v := smul_smul s t v
  one v := one_smul ℂ v

noncomputable def on_N (v : Space n) : ℝ := ∑ i, ‖v i‖ ^ 2

theorem on_N_pos {v : Space n} (hv : v ≠ 0) : 0 < on_N v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  exact Finset.sum_pos' (fun i _ => by positivity) ⟨i, Finset.mem_univ i, by positivity⟩

/-- The projective point of `v`, as the projector onto its line. -/
noncomputable def on_P (v : Space n) : Fin n → Fin n → ℂ :=
  fun a b => v a * (starRingEnd ℂ) (v b) / (on_N v : ℂ)

theorem on_P_smul {t : ℂ} (ht : t ≠ 0) (v : Space n) : on_P (t • v) = on_P v := by
  have h : on_N (t • v) = ‖t‖ ^ 2 * on_N v := by
    simp [on_N, Finset.mul_sum, mul_pow]
  funext a b
  have h2 : t * (starRingEnd ℂ) t = (‖t‖ : ℂ) ^ 2 := Complex.mul_conj' t
  have ht' : t * (starRingEnd ℂ) t ≠ 0 := by simpa using ht
  simp only [on_P, h, Pi.smul_apply, smul_eq_mul, map_mul]
  push_cast
  rw [← h2, show t * v a * ((starRingEnd ℂ) t * (starRingEnd ℂ) (v b)) =
    (t * (starRingEnd ℂ) t) * (v a * (starRingEnd ℂ) (v b)) by ring]
  exact mul_div_mul_left _ _ ht'

theorem on_P_cont {v : Space n} (hv : v ≠ 0) : ContinuousAt on_P v := by
  have hN : Continuous (on_N : Space n → ℝ) := by unfold on_N; fun_prop
  refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => ?_
  refine ContinuousAt.div ?_ ?_ ?_
  · exact ((continuous_apply a).mul (Complex.continuous_conj.comp (continuous_apply b))).continuousAt
  · exact (Complex.continuous_ofReal.comp hN).continuousAt
  · exact_mod_cast (on_N_pos hv).ne'

noncomputable def on_q (v : Space n) : (Fin n → Fin n → ℂ) × ℝ := (on_P v, ‖v‖)
noncomputable def on_q' (v : Space n) : (Fin n → Fin n → ℂ) × ℝ := (on_P v, 0)

theorem on_ne {ℓ : Space n →ₗ[ℂ] ℂ} {v : Space n} (h : ℓ v ≠ 0) : v ≠ 0 := by
  rintro rfl
  exact h (map_zero ℓ)

theorem on_base (ℓ : Space n →ₗ[ℂ] ℂ) : Base (on_r n) ℓ univ (on_q (n := n)) on_q' where
  cont_r := (on_act ℓ).cont_r
  cont_f := (on_act ℓ).cont_f
  hom := (on_act ℓ).hom
  open_Y := isOpen_univ
  inv_Y := fun _ _ _ _ => mem_univ _
  cont_q v _ hv := (on_P_cont (on_ne hv)).prodMk continuous_norm.continuousAt
  cont_q' v _ hv := (on_P_cont (on_ne hv)).prodMk continuousAt_const
  lim v _ hv := by
    have h1 : ContinuousAt (fun p : Space n × ℂ => (on_P p.1, ‖p.2‖ * ‖p.1‖)) (v, 0) :=
      (ContinuousAt.comp (f := Prod.fst) (x := (v, (0 : ℂ))) (on_P_cont (on_ne hv))
        continuousAt_fst).prodMk (by fun_prop)
    have h2 := h1.tendsto.comp (tendsto_comap (f := b) (x := 𝓝 (v, (0:ℂ))))
    have h3 : ((fun p : Space n × ℂ => (on_P p.1, ‖p.2‖ * ‖p.1‖)) ∘ b) =
        fun p => on_q (a (on_r n) p) := by
      funext p
      simp only [Function.comp, b, a, on_q, on_r]
      rw [on_P_smul (Complex.exp_ne_zero _), norm_smul]
    rw [h3] at h2
    simpa [on_q'] using h2

/-- The compact divisor. -/
def on_A (n : ℕ) : Set ((Fin n → Fin n → ℂ) × ℝ) := (on_P '' Metric.sphere (0 : Space n) 1) ×ˢ {0}

theorem on_A_compact : IsCompact (on_A n) := by
  refine IsCompact.prod ((isCompact_sphere 0 1).image_of_continuousOn fun v hv => ?_)
    isCompact_singleton
  refine (on_P_cont ?_).continuousWithinAt
  rintro rfl
  simp at hv

theorem on_P_mem {v : Space n} (hv : v ≠ 0) : on_P v ∈ on_P '' Metric.sphere (0 : Space n) 1 := by
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, on_P_smul ?_ v⟩
  · simp [norm_smul, norm_ne_zero_iff.2 hv]
  · simpa using hv

theorem on_mono {F : SheafComplex k (Space n)} {A A' : Set (Space n × ℂ)} (h : A ⊆ A') {i : ℤ}
    {s : ∀ c : Space n × ℂ, F.V i c.1} (hs : On F Prod.fst A' i s) : On F Prod.fst A i s := by
  intro y hy
  obtain ⟨t, ht, h1⟩ := hs y (h hy)
  exact ⟨t, ht, h1.filter_mono (nhdsWithin_mono y h)⟩

theorem on_mono2 {F : SheafComplex k (Space n)} {A A' : Set (Space n × ℂ)} {i : ℤ}
    {s : ∀ c : Space n × ℂ, F.V i c.1} (hs : On F Prod.fst A' i s) (h : A ⊆ A') :
    On F Prod.fst A i s := on_mono h hs

theorem on_near {M : Specialization (on_r n) I J K} {ℓ : Space n →ₗ[ℂ] ℂ} {i : ℤ}
    (p : ConeG I K ℓ univ i) (hp : ∀ z ∈ on_A n, p ∈ (cone M (on_base ℓ)).N i z) :
    (∃ ε > 0, ∀ c ∈ Cover ℓ, ‖c.1‖ < ε → p.1.1 c = 0) ∧ ∀ c ∈ Cover ℓ, p.2.1 c = 0 := by
  have hne : ∀ c ∈ Cover ℓ, c.1 ≠ 0 := fun c hc => on_ne (ℓ := ℓ) (by
    rw [show ℓ c.1 = Complex.exp c.2 from hc]; exact Complex.exp_ne_zero _)
  constructor
  · obtain ⟨u, v, hu, hv, hKu, hv0, huv⟩ := generalized_tube_lemma
      ((isCompact_sphere (0 : Space n) 1).image_of_continuousOn (f := on_P) fun v hv =>
        (on_P_cont (by rintro rfl; simp at hv)).continuousWithinAt)
      (isCompact_singleton (x := (0 : ℝ))) ((cone M (on_base ℓ)).open_N i p) hp
    obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 (hv.mem_nhds (hv0 rfl))
    refine ⟨ε, hε, fun c hc hcε => ?_⟩
    have h1 : on_q c.1 ∈ {z | p ∈ (cone M (on_base ℓ)).N i z} :=
      huv ⟨hKu (on_P_mem (hne c hc)), hεv (by simpa [on_q] using hcε)⟩
    obtain ⟨U, hU, h2, -⟩ := h1
    exact h2 c ⟨hc, mem_univ _⟩ (mem_of_mem_nhds hU)
  · intro c hc
    obtain ⟨U, hU, -, h2⟩ := hp (on_q' c.1) ⟨on_P_mem (hne c hc), rfl⟩
    exact h2 c ⟨hc, mem_univ _⟩ (mem_of_mem_nhds hU)

/-- Exactness of the total complex, spelled out. -/
theorem on_exact (M : Specialization (on_r n) I J K) (ℓ : Space n →ₗ[ℂ] ℂ)
    (hI : FlabbyAlong I Prod.fst (Cover ℓ)) (hK : FlabbyAlong K Prod.fst (Cover ℓ))
    (hex : ∀ z ∈ on_A n, (cone M (on_base ℓ)).ExAt z) (i : ℤ)
    (s : ∀ c : Space n × ℂ, I.V (i+1+1) c.1) (t : ∀ c : Space n × ℂ, K.V (i+1) c.1)
    (hs : On I Prod.fst (Cover ℓ) (i+1+1) s) (ht : On K Prod.fst (Cover ℓ) (i+1) t)
    {ε : ℝ} (hε : 0 < ε) (h1 : ∀ c ∈ Cover ℓ, ‖c.1‖ < ε → I.d (i+1+1) c.1 (s c) = 0)
    (h2 : ∀ c ∈ Cover ℓ, Transfer M (LiftLog ℓ) (i+1+1) s c + K.d (i+1) c.1 (t c) = 0) :
    ∃ σ, On I Prod.fst (Cover ℓ) (i+1) σ ∧ ∃ τ, On K Prod.fst (Cover ℓ) i τ ∧
      (∃ δ > 0, ∀ c ∈ Cover ℓ, ‖c.1‖ < δ → s c + I.d (i+1) c.1 (σ c) = 0) ∧
      ∀ c ∈ Cover ℓ, t c - (Transfer M (LiftLog ℓ) (i+1) σ c + K.d i c.1 (τ c)) = 0 := by
  let p : ConeG I K ℓ univ (i+1) := (⟨s, on_mono (fun c hc => hc.1) hs⟩,
    ⟨t, on_mono (fun c hc => hc.1) ht⟩)
  obtain ⟨σ, hσ⟩ := Sys.exact_compact (A := cone M (on_base ℓ))
    (cone_flab M (on_base ℓ) hI hK).soft hex i (on_A n) subset_rfl on_A_compact p (by
      rintro ⟨P, x⟩ ⟨-, hx⟩
      have hx' : x = 0 := hx
      subst hx'
      refine ⟨univ ×ˢ Iio ε, prod_mem_nhds univ_mem (Iio_mem_nhds hε), fun c hc hq => ?_,
        fun c hc hq => ?_⟩
      · change -I.d (i+1+1) c.1 (s c) = 0
        rw [h1 c hc.1 hq.2, neg_zero]
      · exact (if_pos hc).trans (h2 c hc.1))
  let σ' : ConeG I K ℓ univ i := σ
  obtain ⟨⟨δ, hδ, h3⟩, h4⟩ := on_near (M := M) (ℓ := ℓ) (i := i+1) _ hσ
  refine ⟨σ'.1.1, on_mono (A' := Cov ℓ univ) (fun c hc => ⟨hc, mem_univ _⟩) σ'.1.2, σ'.2.1,
    on_mono (A' := Cov ℓ univ) (fun c hc => ⟨hc, mem_univ _⟩) σ'.2.2, ⟨δ, hδ, fun c hc hcδ => ?_⟩, fun c hc => ?_⟩
  · have h5 : s c - -I.d (i+1) c.1 (σ'.1.1 c) = 0 := h3 c hc hcδ
    rwa [sub_neg_eq_add] at h5
  · have h5 := h4 c hc
    have h6 : ((cone M (on_base ℓ)).d i σ).2.1 c =
      Transfer M (LiftLog ℓ) (i+1) σ'.1.1 c + K.d i c.1 (σ'.2.1 c) := if_pos ⟨hc, mem_univ _⟩
    rw [← h6]
    exact h5

theorem on_transfer_zero (M : Specialization r I J K) {f : Space n → ℂ} (i : ℤ)
    (s : ∀ c : Space n × ℂ, I.V i c.1) (c : Space n × ℂ)
    (h : ∀ᶠ p in comap b (𝓝 (c.1, 0)), s (a r p, LiftLog f c p) = 0) :
    Transfer M (LiftLog f) i s c = 0 := by
  have hb : Continuous (b : Space n × ℂ → Space n × ℂ) :=
    continuous_fst.prodMk (Complex.continuous_exp.comp continuous_snd)
  have h' : ∀ᶠ p in comap b (𝓝 (c.1, 0)), M.pull.map i p (s (a r p, LiftLog f c p)) = 0 := by
    filter_upwards [h] with p hp
    rw [hp]
    exact map_zero _
  have hv : (Push J b (c.1, 0)).valid i (fun p => M.pull.map i p (s (a r p, LiftLog f c p))) := by
    change ∀ᶠ y in comap b (𝓝 (c.1, 0)),
      (fun p => M.pull.map i p (s (a r p, LiftLog f c p))) ∈ J.localSections i y
    obtain ⟨U, hU, hUs⟩ := h'
    refine ⟨interior U, interior_mem_nhds.2 hU, fun y hy => ?_⟩
    refine J.localAt i y 0 _ ?_ (J.localSections i y).zero_mem
    filter_upwards [(isOpen_interior.preimage hb).mem_nhds hy] with z hz
    exact (hUs (interior_subset hz : b z ∈ U)).symm
  exact Filter.eventually_top.1 (((M.quasi c.1).1 i _ hv).2.1 h') ()

/-- Vanishing near the ends of the orbits, moved along the orbits. -/
theorem on_ends {f : Space n → ℂ} (hA : Act r f) {i : ℤ} (s : ∀ c : Space n × ℂ, I.V i c.1)
    (h : ∀ v, f v = 1 → ∀ᶠ p in comap b (𝓝 (v, 0)), s (a r p, LiftLog f (v, 0) p) = 0)
    {c : Space n × ℂ} (hc : c ∈ Cover f) :
    ∀ᶠ p in comap b (𝓝 (c.1, 0)), s (a r p, LiftLog f c p) = 0 := by
  obtain ⟨v, w⟩ := c
  have hc' : f v = Complex.exp w := hc
  let g : Space n × ℂ → Space n × ℂ := fun p => (r (Complex.exp (-w)) p.1, p.2 + w)
  have h1 : Tendsto g (comap b (𝓝 (v, 0))) (comap b (𝓝 (r (Complex.exp (-w)) v, 0))) := by
    rw [tendsto_comap_iff]
    have h2 : ContinuousAt (fun p : Space n × ℂ =>
        (r (Complex.exp (-w)) p.1, p.2 * Complex.exp w)) (v, 0) :=
      ContinuousAt.prodMk
        ((hA.cont_r.comp (continuous_const.prodMk continuous_fst)).continuousAt) (by fun_prop)
    have h3 := h2.tendsto.comp (tendsto_comap (f := b) (x := 𝓝 (v, (0:ℂ))))
    have h4 : (fun p : Space n × ℂ => (r (Complex.exp (-w)) p.1, p.2 * Complex.exp w)) ∘ b =
        b ∘ g := by
      funext p
      simp [b, g, Complex.exp_add]
    rw [h4] at h3
    simpa using h3
  have h5 := h1.eventually (h (r (Complex.exp (-w)) v) (by
    rw [hA.hom, hc', ← Complex.exp_add]; simp))
  have key : ∀ c c' : Space n × ℂ, c = c' → s c = 0 → s c' = 0 := by
    rintro c _ rfl h
    exact h
  filter_upwards [h5] with p hp
  have e1 : a r (g p) = a r p := by
    simp only [a, g]
    rw [hA.act, ← Complex.exp_add]
    congr 2
    ring
  have e2 : LiftLog f (r (Complex.exp (-w)) v, 0) (g p) = LiftLog f (v, w) p := by
    simp only [LiftLog, g, hA.hom, hc']
    rw [mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
    ring
  exact key _ _ (Prod.ext e1 e2) hp

theorem on_end_cover (ℓ : Space n →ₗ[ℂ] ℂ) {v : Space n} (hv : ℓ v = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in comap b (𝓝 (v, 0)),
      (a (on_r n) p, LiftLog ℓ (v, 0) p) ∈ Cover ℓ ∧ ‖a (on_r n) p‖ < ε := by
  have hℓ : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have h1 : ∀ᶠ p : Space n × ℂ in 𝓝 (v, 0), ℓ p.1 ≠ 0 ∧ ‖p.2‖ * ‖p.1‖ < ε := by
    refine Filter.Eventually.and ?_ ?_
    · exact (hℓ.comp continuous_fst).continuousAt.eventually_ne (by simp [hv])
    · have h2 : ContinuousAt (fun p : Space n × ℂ => ‖p.2‖ * ‖p.1‖) (v, 0) := by fun_prop
      exact h2.eventually_lt continuousAt_const (by simpa using hε)
  filter_upwards [tendsto_comap.eventually h1] with p hp
  have h3 : ℓ p.1 ≠ 0 := hp.1
  have h4 : ‖Complex.exp p.2‖ * ‖p.1‖ < ε := hp.2
  constructor
  · change ℓ (Complex.exp p.2 • p.1) = Complex.exp (0 + Complex.log (ℓ p.1 / ℓ v) + p.2)
    rw [hv, div_one, zero_add, Complex.exp_add, Complex.exp_log h3, map_smul, smul_eq_mul, mul_comm]
  · change ‖Complex.exp p.2 • p.1‖ < ε
    rwa [norm_smul]

theorem on_Wh (ℓ : Space n →ₗ[ℂ] ℂ) {ε : ℝ} (hε : 0 < ε) :
    Wh (on_r n) ℓ (univ ∩ {v | ℓ v = 1}) (fun σ => ((Real.log (ε / ‖σ‖) : ℝ) : EReal)) =
      Cover ℓ ∩ {c | ‖c.1‖ < ε} := by
  ext ⟨v, w⟩
  refine and_congr_right fun hc => ?_
  have hc' : ℓ v = Complex.exp w := hc
  have hne : ℓ v ≠ 0 := by rw [hc']; exact Complex.exp_ne_zero _
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (on_ne hne)
  have hE : 0 < Real.exp w.re := Real.exp_pos _
  have h1 : ‖on_r n (ℓ v)⁻¹ v‖ = ‖v‖ / Real.exp w.re := by
    simp only [on_r]
    rw [norm_smul, hc', norm_inv, Complex.norm_exp, div_eq_inv_mul]
  have h2 : on_r n (ℓ v)⁻¹ v ∈ univ ∩ {v | ℓ v = 1} := ⟨mem_univ _, by simp [on_r, hne]⟩
  have h3 : ((w.re : EReal) < ((Real.log (ε / ‖on_r n (ℓ v)⁻¹ v‖) : ℝ) : EReal)) ↔ ‖v‖ < ε := by
    rw [EReal.coe_lt_coe_iff, h1, Real.lt_log_iff_exp_lt (by positivity), div_div_eq_mul_div,
      lt_div_iff₀ hv]
    constructor <;> intro h <;> nlinarith
  exact ⟨fun h => h3.1 h.2, fun h => ⟨h2, h3.2 h⟩⟩

theorem on_height (ℓ : Space n →ₗ[ℂ] ℂ) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun σ : Space n => ((Real.log (ε / ‖σ‖) : ℝ) : EReal))
      (univ ∩ {v | ℓ v = 1}) := by
  have h0 : ∀ v ∈ univ ∩ {v : Space n | ℓ v = 1}, ‖v‖ ≠ 0 := fun v hv =>
    norm_ne_zero_iff.2 (on_ne (ℓ := ℓ) (by rw [show ℓ v = 1 from hv.2]; exact one_ne_zero))
  refine continuous_coe_real_ereal.comp_continuousOn (ContinuousOn.log
    (continuousOn_const.div continuous_norm.continuousOn h0) fun v hv => ?_)
  exact div_ne_zero hε.ne' (h0 v hv)

theorem on_ev {C : Set (Space n × ℂ)} {Q : Space n × ℂ → Prop} :
    (∀ᶠ y in comap Prod.fst (𝓝 (0 : Space n)) ⊓ 𝓟 C, Q y) ↔
      ∃ ε > 0, ∀ c ∈ C, ‖c.1‖ < ε → Q c := by
  rw [eventually_inf_principal,
    ((Metric.nhds_basis_ball (x := (0 : Space n))).comap Prod.fst).eventually_iff]
  constructor
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun c hc hcε => h (by simpa using hcε) hc⟩
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun c hcε hc => h c hc (by simpa using hcε)⟩

theorem on_valid {F : SheafComplex k (Space n)} {f : Space n → ℂ} {i : ℤ}
    {s : ∀ c : Space n × ℂ, F.V i c.1} (h : (Nearby F f 0).valid i s) :
    ∃ ε > 0, On F Prod.fst (Cover f ∩ {c | ‖c.1‖ < ε}) i s := by
  obtain ⟨U, hU, _, hs⟩ := h
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨ε, hε, on_mono2 hs fun c hc => ⟨hc.1, hεU (by simpa using hc.2)⟩⟩

theorem on_valid' {F : SheafComplex k (Space n)} {f : Space n → ℂ} {i : ℤ}
    {s : ∀ c : Space n × ℂ, F.V i c.1} {ε : ℝ} (hε : 0 < ε)
    (h : On F Prod.fst (Cover f ∩ {c | ‖c.1‖ < ε}) i s) : (Nearby F f 0).valid i s :=
  ⟨Metric.ball 0 ε, Metric.ball_mem_nhds _ hε, Metric.isOpen_ball,
    on_mono2 h fun c hc => ⟨hc.1, by simpa using hc.2⟩⟩

/-- A section over the whole cover closed near the ends has a closed transfer. -/
theorem on_transfer_eq (M : Specialization (on_r n) I J K) (ℓ : Space n →ₗ[ℂ] ℂ) (i : ℤ)
    (s s' : ∀ c : Space n × ℂ, I.V i c.1)
    (h : ∀ v ∈ univ ∩ {v | ℓ v = 1}, ∀ᶠ p in comap b (𝓝 (v, 0)),
      s (a (on_r n) p, LiftLog ℓ (v, 0) p) = s' (a (on_r n) p, LiftLog ℓ (v, 0) p))
    {c : Space n × ℂ} (hc : c ∈ Cover ℓ) :
    Transfer M (LiftLog ℓ) i s c = Transfer M (LiftLog ℓ) i s' c := by
  have h1 := on_transfer_zero M (f := ℓ) i (s - s') c (on_ends (on_act ℓ) (s - s') (fun v hv => by
    filter_upwards [h v ⟨mem_univ _, hv⟩] with p hp
    exact sub_eq_zero.2 hp) hc)
  rw [map_sub] at h1
  exact sub_eq_zero.1 h1

theorem on_nearby (M : Specialization (on_r n) I J K) (ℓ : Space n →ₗ[ℂ] ℂ)
    (hI : FlabbyAlong I Prod.fst (Cover ℓ)) (hK : FlabbyAlong K Prod.fst (Cover ℓ))
    (hex : ∀ z ∈ on_A n, (cone M (on_base ℓ)).ExAt z)
    (hch : (Nearby I ℓ 0).Chain (Nearby K ℓ 0) (Transfer M (LiftLog ℓ))) :
    (Nearby I ℓ 0).QuasiIso (Nearby K ℓ 0) (Transfer M (LiftLog ℓ)) := by
  have hopen : ∀ ε : ℝ, IsOpen {c : Space n × ℂ | ‖c.1‖ < ε} := fun ε =>
    isOpen_lt (by fun_prop) continuous_const
  have hcov : Cov (ℓ : Space n → ℂ) univ ⊆ Cover ℓ := fun c hc => hc.1
  refine ⟨hch, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
    rintro (s₀ : ∀ c : Space n × ℂ, I.V (j+1+1) c.1) ⟨hs₀, hcl₀⟩ ⟨t₀, ht₀, hst₀⟩
    obtain ⟨ε₁, hε₁, h1⟩ := on_valid hs₀
    obtain ⟨s, hs, hss⟩ := hI (j+1+1) {c | ‖c.1‖ < ε₁} (hopen ε₁) s₀ h1
    have hSs : ∀ᶠ c in (Nearby K ℓ 0).L, Transfer M (LiftLog ℓ) (j+1+1) (s - s₀) c = 0 := by
      refine (hch (j+1+1) (s - s₀) (on_valid' hε₁ ?_)).2.1 ?_
      · exact (secOn I (Cover ℓ ∩ {c | ‖c.1‖ < ε₁}) (j+1+1)).sub_mem
          (on_mono inter_subset_left hs) h1
      · exact on_ev.2 ⟨ε₁, hε₁, fun c hc hcε => sub_eq_zero.2 (hss c ⟨hc, hcε⟩)⟩
    obtain ⟨ε₂, hε₂, h2⟩ := on_ev.1 (hSs.and hst₀)
    obtain ⟨ε₃, hε₃, h3⟩ := on_valid ht₀
    obtain ⟨ε₄, hε₄, h4⟩ := on_ev.1 hcl₀
    obtain ⟨ε, hε, hε1, hε2, hε3, hε4⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ :=
      ⟨min (min ε₁ ε₂) (min ε₃ ε₄), by positivity, by simp, by simp, by simp, by simp⟩
    have hds : ∀ c ∈ Cover ℓ, ‖c.1‖ < ε → I.d (j+1+1) c.1 (s c) = 0 := fun c hc hcε => by
      rw [hss c ⟨hc, hcε.trans_le hε1⟩]
      exact h4 c hc (hcε.trans_le hε4)
    have hSt : ∀ c ∈ Cover ℓ, ‖c.1‖ < ε →
        Transfer M (LiftLog ℓ) (j+1+1) s c = K.d (j+1) c.1 (t₀ c) := fun c hc hcε => by
      obtain ⟨h5, h6⟩ := h2 c hc (hcε.trans_le hε2)
      rw [map_sub] at h5
      exact (sub_eq_zero.1 h5).trans h6.symm
    obtain ⟨σ₁, hσ₁, hσe⟩ := master_inj M (on_act ℓ) hI hK univ isOpen_univ
      (fun σ => ((Real.log (ε / ‖σ‖) : ℝ) : EReal)) (on_height ℓ hε)
      (fun v _ => EReal.bot_lt_coe _) (j+1) s hs (fun σ hσ => by
        filter_upwards [on_end_cover ℓ hσ.2 hε] with p hp
        exact hds _ hp.1 hp.2) t₀
      (by rw [on_Wh ℓ hε]
          exact on_mono2 h3 fun c hc => ⟨hc.1, lt_of_lt_of_le hc.2 hε3⟩)
      (by rw [on_Wh ℓ hε]; exact fun c hc => hSt c hc.1 hc.2)
    have hT := transfer_on M (on_base ℓ) (j+1) σ₁ (on_mono hcov hσ₁)
    have hSd : ∀ c ∈ Cover ℓ, Transfer M (LiftLog ℓ) (j+1+1) s c =
        K.d (j+1) c.1 (Transfer M (LiftLog ℓ) (j+1) σ₁ c) := fun c hc =>
      (on_transfer_eq M ℓ (j+1+1) s (fun c => I.d (j+1) c.1 (σ₁ c)) hσe hc).trans
        (hT.2 c ⟨hc, mem_univ _⟩).symm
    obtain ⟨σ, hσ, τ, hτ, ⟨δ, hδ, h7⟩, h8⟩ := on_exact M ℓ hI hK hex j s
      (-Transfer M (LiftLog ℓ) (j+1) σ₁) hs
      ((secOn K (Cover ℓ) (j+1)).neg_mem (on_mono2 hT.1 fun c hc => ⟨hc, mem_univ _⟩)) hε hds
      (fun c hc => by
        rw [hSd c hc, Pi.neg_apply, map_neg, add_neg_cancel])
    refine ⟨-σ, on_valid' hδ (on_mono inter_subset_left ((secOn I (Cover ℓ) (j+1)).neg_mem hσ)),
      on_ev.2 ⟨min δ ε, by positivity, fun c hc hcε => ?_⟩⟩
    have h9 := h7 c hc (hcε.trans_le (min_le_left _ _))
    rw [hss c ⟨hc, (hcε.trans_le (min_le_right _ _)).trans_le hε1⟩] at h9
    change I.d (j+1) c.1 (-σ c) = s₀ c
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left h9).symm
  · rintro (t₀ : ∀ c : Space n × ℂ, K.V (i+1) c.1) ⟨ht₀, hcl₀⟩
    obtain ⟨ε₃, hε₃, h3⟩ := on_valid ht₀
    obtain ⟨ε₄, hε₄, h4⟩ := on_ev.1 hcl₀
    obtain ⟨ε, hε, hε3, hε4⟩ : ∃ ε > 0, ε ≤ ε₃ ∧ ε ≤ ε₄ :=
      ⟨min ε₃ ε₄, by positivity, by simp, by simp⟩
    obtain ⟨s₁, hs₁, hce, τ, hτ, hst⟩ := master_surj M (on_act ℓ) hI hK univ isOpen_univ
      (fun σ => ((Real.log (ε / ‖σ‖) : ℝ) : EReal)) (on_height ℓ hε)
      (fun _ _ => EReal.bot_lt_coe _) i t₀
      (by rw [on_Wh ℓ hε]
          exact on_mono2 h3 fun c hc => ⟨hc.1, lt_of_lt_of_le hc.2 hε3⟩)
      (by rw [on_Wh ℓ hε]; exact fun c hc => h4 c hc.1 (lt_of_lt_of_le hc.2 hε4))
    rw [on_Wh ℓ hε] at hτ hst
    have hT := transfer_on M (on_base ℓ) (i+1) s₁ (on_mono hcov hs₁)
    have hSd : ∀ c ∈ Cover ℓ, K.d (i+1) c.1 (Transfer M (LiftLog ℓ) (i+1) s₁ c) = 0 :=
      fun c hc => by
        rw [hT.2 c ⟨hc, mem_univ _⟩, on_transfer_eq M ℓ (i+1+1) (fun c => I.d (i+1) c.1 (s₁ c)) 0
          hce hc, map_zero]
        rfl
    obtain ⟨σ, hσ, τ', hτ', ⟨δ, hδ, h7⟩, h8⟩ := on_exact M ℓ hI hK hex i 0
      (Transfer M (LiftLog ℓ) (i+1) s₁) ((secOn I (Cover ℓ) (i+1+1)).zero_mem)
      (on_mono2 hT.1 fun c hc => ⟨hc, mem_univ _⟩) hε (fun c hc _ => map_zero _)
      (fun c hc => by
        rw [hSd c hc, map_zero, add_zero]
        rfl)
    refine ⟨σ, ⟨on_valid' hδ (on_mono inter_subset_left hσ), on_ev.2 ⟨δ, hδ, fun c hc hcδ => ?_⟩⟩,
      τ + τ', on_valid' hε ((secOn K (Cover ℓ ∩ {c | ‖c.1‖ < ε}) i).add_mem hτ
        (on_mono inter_subset_left hτ')), on_ev.2 ⟨ε, hε, fun c hc hcε => ?_⟩⟩
    · have h9 := h7 c hc hcδ
      rw [Pi.zero_apply, zero_add] at h9
      exact h9
    · have h9 := sub_eq_zero.1 (h8 c hc)
      have h10 := hst c ⟨hc, hcε⟩
      change K.d i c.1 (τ c + τ' c) = t₀ c - Transfer M (LiftLog ℓ) (i+1) σ c
      rw [map_add, ← h10, h9]
      abel

/-- The affine chart `j` of the blow-up, off the exceptional divisor. -/
noncomputable def on_c (j : Fin n) (v : Space n) : Space n :=
  Function.update (fun i => v i / v j) j (v j)

theorem on_blow_c {j : Fin n} {v : Space n} (hv : v j ≠ 0) : blow j (on_c j v) = v := by
  funext i
  by_cases h : i = j
  · subst h
    simp [blow, direction, on_c]
  · simp only [blow, direction, on_c, Function.update_self, Pi.smul_apply, smul_eq_mul,
      Function.update_of_ne h]
    field_simp

theorem on_c_blow {j : Fin n} {x : Space n} (hx : x j ≠ 0) : on_c j (blow j x) = x := by
  funext i
  by_cases h : i = j
  · subst h
    simp [blow, direction, on_c]
  · simp only [blow, direction, on_c, Function.update_self, Pi.smul_apply, smul_eq_mul,
      Function.update_of_ne h, mul_one]
    field_simp

theorem on_blow_cont (j : Fin n) : Continuous (blow j : Space n → Space n) :=
  (continuous_apply j).smul (continuous_id.update j continuous_const)

theorem on_c_cont {j : Fin n} {v : Space n} (hv : v j ≠ 0) : ContinuousAt (on_c j) v := by
  refine continuousAt_pi.2 fun i => ?_
  by_cases h : i = j
  · subst h
    simpa [on_c] using (continuous_apply i).continuousAt
  · simp only [on_c, Function.update_of_ne h]
    exact (continuous_apply i).continuousAt.div (continuous_apply j).continuousAt hv

theorem on_scale_cont (j : Fin n) :
    Continuous (fun p : ℂ × Space n => scaleNormal j p.1 p.2) :=
  continuous_snd.update j (continuous_fst.mul ((continuous_apply j).comp continuous_snd))

theorem on_c_smul {j : Fin n} {t : ℂ} (ht : t ≠ 0) (v : Space n) :
    on_c j (t • v) = scaleNormal j t (on_c j v) := by
  funext i
  by_cases h : i = j
  · subst h
    simp [scaleNormal, on_c]
  · simp only [scaleNormal, on_c, Function.update_of_ne h, Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ ht

theorem on_chart (ℓ : Space n →ₗ[ℂ] ℂ) (j : Fin n) :
    Chart (on_r n) ℓ j ℓ {v | v j ≠ 0} (on_c j) where
  base := {
    cont_r := (on_act ℓ).cont_r
    cont_f := (on_act ℓ).cont_f
    hom := (on_act ℓ).hom
    open_Y := isOpen_ne_fun (continuous_apply j) continuous_const
    inv_Y := fun t ht v hv => mul_ne_zero ht hv
    cont_q := fun v hv _ => on_c_cont hv
    cont_q' := fun v hv _ => ContinuousAt.comp (g := scaleNormal j 0)
      ((on_scale_cont j).comp (continuous_const.prodMk continuous_id)).continuousAt (on_c_cont hv)
    lim := fun v hv _ => by
      have h1 : ContinuousAt (fun p : Space n × ℂ => scaleNormal j p.2 (on_c j p.1)) (v, 0) :=
        ContinuousAt.comp (g := fun p : ℂ × Space n => scaleNormal j p.1 p.2)
          (f := fun p : Space n × ℂ => (p.2, on_c j p.1)) (on_scale_cont j).continuousAt
          (continuousAt_snd.prodMk (ContinuousAt.comp (f := Prod.fst) (x := (v, (0 : ℂ)))
            (on_c_cont hv) continuousAt_fst))
      have h2 := h1.tendsto.comp (tendsto_comap (f := b) (x := 𝓝 (v, (0:ℂ))))
      have h3 : ((fun p : Space n × ℂ => scaleNormal j p.2 (on_c j p.1)) ∘ b) =
          fun p => on_c j (a (on_r n) p) := by
        funext p
        exact (on_c_smul (Complex.exp_ne_zero _) _).symm
      rwa [h3] at h2 }
  inj := fun v hv v' hv' h => by rw [← on_blow_c hv, h, on_blow_c hv']
  opn := fun v hv => by
    intro S hS
    have h1 : on_c j ⁻¹' S ∈ 𝓝 (blow j (on_c j v)) := by rw [on_blow_c hv]; exact hS
    have h2 : (on_c j v) j ≠ 0 := by simpa [on_c] using hv
    filter_upwards [(on_blow_cont j).continuousAt.preimage_mem_nhds h1,
      (continuous_apply j).continuousAt.eventually_ne h2] with x hx hxj
    have h3 : on_c j (blow j x) ∈ S := hx
    rwa [on_c_blow hxj] at h3
  img := fun x hx => ⟨blow j x, by simpa [blow, direction] using hx, on_c_blow hx⟩
  equi := fun t ht v _ => on_c_smul ht v
  func := fun v hv => by rw [on_blow_c hv]

/-- The chart maps to the base. -/
theorem on_phi_cont (j : Fin n) :
    Continuous fun x : Space n => (on_P (direction j x), ‖blow j x‖) := by
  have h1 : Continuous (direction j : Space n → Space n) :=
    continuous_id.update j continuous_const
  refine Continuous.prodMk ?_ (on_blow_cont j).norm
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine ContinuousAt.comp (g := on_P) (on_P_cont fun h => ?_) h1.continuousAt
  have := congrFun h j
  simp [direction] at this

theorem on_phi {j : Fin n} {v : Space n} (hv : v j ≠ 0) :
    on_P (direction j (on_c j v)) = on_P v := by
  have h : v = (v j) • direction j (on_c j v) := by
    conv_lhs => rw [← on_blow_c hv]
    simp [blow, on_c]
  conv_rhs => rw [h]
  exact (on_P_smul hv _).symm

theorem on_dir_scale (j : Fin n) (t : ℂ) (x : Space n) :
    direction j (scaleNormal j t x) = direction j x := by
  simp [direction, scaleNormal]

theorem on_blow_scale (j : Fin n) (x : Space n) : blow j (scaleNormal j 0 x) = 0 := by
  simp [blow, scaleNormal]

/-- Points near the divisor lie in the chart, near the corresponding point. -/
theorem on_psi {j : Fin n} {v₀ : Space n} (hv₀ : v₀ j ≠ 0) {W' : Set (Space n)}
    (hW' : W' ∈ 𝓝 (scaleNormal j 0 (on_c j v₀))) :
    ∃ W ∈ 𝓝 (on_q' v₀), (∀ v : Space n, v ≠ 0 → on_q v ∈ W → v j ≠ 0 ∧ on_c j v ∈ W') ∧
      ∀ v : Space n, v ≠ 0 → on_q' v ∈ W → v j ≠ 0 ∧ scaleNormal j 0 (on_c j v) ∈ W' := by
  let Θ : ((Fin n → Fin n → ℂ) × ℝ) × ℂ → Space n := fun p =>
    Function.update (fun i => p.1.1 i j / p.1.1 j j) j p.2
  have hPne : ∀ v : Space n, v j ≠ 0 → on_P v j j ≠ 0 := fun v hv => by
    have h1 : (on_N v : ℂ) ≠ 0 := by
      exact_mod_cast (on_N_pos (fun h => hv (by rw [h]; rfl))).ne'
    exact div_ne_zero (mul_ne_zero hv (by simpa using hv)) h1
  have hPj : ∀ v : Space n, on_P v j j ≠ 0 → v j ≠ 0 := fun v h hv => h (by simp [on_P, hv])
  have hrat : ∀ v : Space n, v j ≠ 0 → ∀ i, on_P v i j / on_P v j j = v i / v j := fun v hv i => by
    have h1 : (on_N v : ℂ) ≠ 0 := by
      exact_mod_cast (on_N_pos (fun h => hv (by rw [h]; rfl))).ne'
    have h2 : (starRingEnd ℂ) (v j) ≠ 0 := by simpa using hv
    simp only [on_P]
    field_simp
  have hΘ : ∀ v : Space n, v j ≠ 0 → ∀ x : ℝ, ∀ c : ℂ,
      Θ ((on_P v, x), c) = Function.update (fun i => v i / v j) j c := fun v hv x c => by
    simp only [Θ, hrat v hv]
  have hc0 : ∀ v : Space n, scaleNormal j 0 (on_c j v) =
      Function.update (fun i => v i / v j) j 0 := fun v => by
    simp [scaleNormal, on_c]
  have hcont : ContinuousAt Θ (on_q' v₀, 0) := by
    refine continuousAt_pi.2 fun i => ?_
    by_cases h : i = j
    · subst h
      simpa [Θ] using continuousAt_snd
    · simp only [Θ, Function.update_of_ne h]
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (hPne v₀ hv₀)
  have hmem : Θ ⁻¹' W' ∈ 𝓝 (on_q' v₀, (0 : ℂ)) := by
    refine hcont.preimage_mem_nhds ?_
    rw [show Θ (on_q' v₀, 0) = scaleNormal j 0 (on_c j v₀) from
      (hΘ v₀ hv₀ 0 0).trans (hc0 v₀).symm]
    exact hW'
  rw [nhds_prod_eq] at hmem
  obtain ⟨W₁, hW₁, V, hV, hWV⟩ := Filter.mem_prod_iff.1 hmem
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  have hW2 : {z : (Fin n → Fin n → ℂ) × ℝ | z.1 j j ≠ 0} ∈ 𝓝 (on_q' v₀) :=
    ContinuousAt.eventually_ne (g := fun z : (Fin n → Fin n → ℂ) × ℝ => z.1 j j)
      (by fun_prop) (hPne v₀ hv₀)
  have hW3 : {z : (Fin n → Fin n → ℂ) × ℝ | z.2 < δ} ∈ 𝓝 (on_q' v₀) :=
    ContinuousAt.eventually_lt (f := fun z : (Fin n → Fin n → ℂ) × ℝ => z.2) (by fun_prop)
      continuousAt_const hδ
  refine ⟨W₁ ∩ ({z | z.1 j j ≠ 0} ∩ {z | z.2 < δ}), inter_mem hW₁ (inter_mem hW2 hW3),
    fun v _ hv => ?_, fun v _ hv => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hv
    have hvj := hPj v h2
    refine ⟨hvj, ?_⟩
    have h4 : v j ∈ V := hδV (by
      rw [mem_ball_zero_iff]
      exact (norm_le_pi_norm v j).trans_lt h3)
    have h5 : Θ (on_q v, v j) ∈ W' := hWV (mk_mem_prod h1 h4)
    rwa [show Θ (on_q v, v j) = on_c j v from hΘ v hvj _ _] at h5
  · obtain ⟨h1, h2, h3⟩ := hv
    have hvj := hPj v h2
    refine ⟨hvj, ?_⟩
    have h5 : Θ (on_q' v, 0) ∈ W' := hWV (mk_mem_prod h1 (mem_of_mem_nhds hV))
    rwa [show Θ (on_q' v, 0) = scaleNormal j 0 (on_c j v) from
      (hΘ v hvj _ _).trans (hc0 v).symm] at h5

/-- Exactness of the cone at a point of the divisor, from exactness in a chart. -/
theorem on_exAt (M : Specialization (on_r n) I J K) (ℓ : Space n →ₗ[ℂ] ℂ)
    (hI : FlabbyAlong I Prod.fst (Cover ℓ)) (hK : FlabbyAlong K Prod.fst (Cover ℓ))
    {j : Fin n} {v₀ : Space n} (hv₀ : v₀ j ≠ 0)
    (hex : (cone M (on_chart ℓ j).base).ExAt (scaleNormal j 0 (on_c j v₀))) :
    (cone M (on_base ℓ)).ExAt (on_q' v₀) := by
  intro i s hs
  have hne : ∀ c ∈ Cover ℓ, c.1 ≠ 0 := fun c hc => on_ne (ℓ := ℓ) (by
    rw [show ℓ c.1 = Complex.exp c.2 from hc]; exact Complex.exp_ne_zero _)
  let s' : ConeG I K ℓ univ (i+1) := s
  have hsub : Cov ℓ {v : Space n | v j ≠ 0} ⊆ Cov ℓ univ := fun c hc => ⟨hc.1, mem_univ _⟩
  let p : ConeG I K ℓ {v : Space n | v j ≠ 0} (i+1) :=
    (⟨s'.1.1, on_mono hsub s'.1.2⟩, ⟨s'.2.1, on_mono hsub s'.2.2⟩)
  obtain ⟨U, hU, hU1, hU2⟩ := hs
  have hpt : (on_P (direction j (scaleNormal j 0 (on_c j v₀))),
      ‖blow j (scaleNormal j 0 (on_c j v₀))‖) = on_q' v₀ := by
    rw [on_dir_scale, on_phi hv₀, on_blow_scale, norm_zero]
    rfl
  obtain ⟨σ, W', hW', h1, h2⟩ := hex i p (by
    refine ⟨(fun x : Space n => (on_P (direction j x), ‖blow j x‖)) ⁻¹' U,
      (on_phi_cont j).continuousAt.preimage_mem_nhds (by rw [hpt]; exact hU),
      fun c hc hq => ?_, fun c hc hq => ?_⟩
    · refine hU1 c (hsub hc) ?_
      have h3 : (on_P (direction j (on_c j c.1)), ‖blow j (on_c j c.1)‖) ∈ U := hq
      rw [on_phi hc.2, on_blow_c hc.2] at h3
      exact h3
    · have h3 : (on_P (direction j (scaleNormal j 0 (on_c j c.1))),
        ‖blow j (scaleNormal j 0 (on_c j c.1))‖) ∈ U := hq
      rw [on_dir_scale, on_phi hc.2, on_blow_scale, norm_zero] at h3
      have h4 := hU2 c (hsub hc) h3
      exact (if_pos hc).trans ((if_pos (hsub hc)).symm.trans h4))
  let σ' : ConeG I K ℓ {v : Space n | v j ≠ 0} i := σ
  have hYo : IsOpen {c : Space n × ℂ | c.1 j ≠ 0} :=
    isOpen_ne_fun ((continuous_apply j).comp continuous_fst) continuous_const
  obtain ⟨σ₁, hσ₁, hσ₁e⟩ := hI (i+1) _ hYo σ'.1.1 σ'.1.2
  obtain ⟨σ₂, hσ₂, hσ₂e⟩ := hK i _ hYo σ'.2.1 σ'.2.2
  let ρ : ConeG I K ℓ univ i :=
    (⟨σ₁, on_mono (fun c hc => hc.1) hσ₁⟩, ⟨σ₂, on_mono (fun c hc => hc.1) hσ₂⟩)
  have hS : ∀ c ∈ Cov ℓ {v : Space n | v j ≠ 0},
      Transfer M (LiftLog ℓ) (i+1) σ₁ c = Transfer M (LiftLog ℓ) (i+1) σ'.1.1 c := fun c hc => by
    have h3 := transfer_local M (on_chart ℓ j).base (i+1) (σ₁ - σ'.1.1)
      ((secOn I (Cov ℓ {v : Space n | v j ≠ 0}) (i+1)).sub_mem
        (on_mono (fun c hc => hc.1) hσ₁) σ'.1.2) univ isOpen_univ
      (fun c hc _ => sub_eq_zero.2 (hσ₁e c hc)) c hc (mem_univ _)
    rw [map_sub] at h3
    exact sub_eq_zero.1 h3
  obtain ⟨W, hW, hWa, hWb⟩ := on_psi hv₀ hW'
  refine ⟨ρ, W, hW, fun c hc hq => ?_, fun c hc hq => ?_⟩
  · obtain ⟨h3, h4⟩ := hWa c.1 (hne c hc.1) hq
    have h5 : s'.1.1 c - -I.d (i+1) c.1 (σ'.1.1 c) = 0 := h1 c ⟨hc.1, h3⟩ h4
    change s'.1.1 c - -I.d (i+1) c.1 (σ₁ c) = 0
    rw [hσ₁e c ⟨hc.1, h3⟩]
    exact h5
  · obtain ⟨h3, h4⟩ := hWb c.1 (hne c hc.1) hq
    have hcY : c ∈ Cov ℓ {v : Space n | v j ≠ 0} := ⟨hc.1, h3⟩
    have h5 := h2 c hcY h4
    have h6 : ((cone M (on_chart ℓ j).base).d i σ).2.1 c =
      Transfer M (LiftLog ℓ) (i+1) σ'.1.1 c + K.d i c.1 (σ'.2.1 c) := if_pos hcY
    have h7 : ((cone M (on_base ℓ)).d i ρ).2.1 c =
      Transfer M (LiftLog ℓ) (i+1) σ₁ c + K.d i c.1 (σ₂ c) := if_pos hc
    change s'.2.1 c - ((cone M (on_base ℓ)).d i ρ).2.1 c = 0
    rw [h7, hS c hcY, hσ₂e c hcY, ← h6]
    exact h5

theorem on_exAt_all {F : SheafComplex k (Space n)} (hF : Bounded F) (R : Resolution F id I)
    (M : Specialization (on_r n) I J K) (ℓ : Space n →ₗ[ℂ] ℂ)
    (hI : FlabbyAlong I Prod.fst (Cover ℓ)) (hK : FlabbyAlong K Prod.fst (Cover ℓ))
    (hT : ∀ j, TransverseChart F ℓ j) :
    ∀ z ∈ on_A n, (cone M (on_base ℓ)).ExAt z := by
  rintro ⟨P, x⟩ ⟨⟨v₀, hv₀, hP⟩, hx⟩
  have hx' : x = 0 := hx
  have hP' : on_P v₀ = P := hP
  subst hx' hP'
  obtain ⟨j, hj⟩ : ∃ j, v₀ j ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : v₀ = 0 := funext h
    subst h0
    simp at hv₀
  refine on_exAt M ℓ hI hK hj ?_
  have h0 : (scaleNormal j 0 (on_c j v₀)) j = 0 := by simp [scaleNormal]
  by_cases h : ℓ (direction j (scaleNormal j 0 (on_c j v₀))) = 0
  · exact cone_exAt_transverse hF R M (on_act ℓ) hI hK (on_chart ℓ j)
      (fun v hv => (on_c_cont hv).continuousWithinAt) continuous_id
      (fun v hv => (on_blow_c hv).symm) (hT j) ⟨h0, h⟩
  · exact cone_exAt_smooth M (on_act ℓ) hI hK (on_chart ℓ j) h0 h

theorem part_one {F : SheafComplex k (Space n)} (hF : Bounded F) (ℓ : Space n →ₗ[ℂ] ℂ) :
    Compare F id (fun t v => t • v) ℓ {0} (∀ j, TransverseChart F ℓ j) := by
  obtain ⟨I, K, J, R, M, hI, hK, hC⟩ := exists_models F id continuous_id (on_r n)
    (on_act ℓ).cont_r ℓ (on_act ℓ).cont_f (on_act ℓ).hom {0} (fun x _ => by
      simp [on_r, mem_singleton_iff.1 ‹x ∈ ({0} : Set (Space n))›])
  refine ⟨I, K, J, R, M, hI, hK, ?_⟩
  rintro x hx
  have hx' : x = 0 := hx
  subst hx'
  obtain ⟨h1, h2, h3, -⟩ := hC 0 rfl
  exact ⟨h1, h2, h3, fun hT => ⟨on_nearby M ℓ hI hK (on_exAt_all hF R M ℓ hI hK hT) h2,
    slice_quasi M (Or.inl fun _ _ => rfl) R.flabby (zero_smul ℂ _) h1⟩⟩

end Master

end Verdier

theorem OMA.solution : type_of% @OMA.S_mo_57958.main := by
  intro k _ n F hF _ ℓ
  exact ⟨Verdier.part_one hF ℓ, fun j hj => Verdier.part_two hF ℓ j hj⟩
