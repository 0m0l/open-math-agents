import OMAStatements.S_mo_419641
import Mathlib

/-!
Rescale local integral curves and concatenate their endpoints. Continuous
words preserve sampled orbit closures. For periodic flows, a finite
subcover of the time circle turns dense integer samples into dense
nonnegative samples. Coordinate translations separate on the two-torus.
-/

noncomputable section
namespace OMA.S_mo_419641.Proof
open Set Filter
open scoped Topology

theorem walk_append {I X : Type*} (f : I → X → X) (v w : List I) (x : X) :
    walk f (v++w) x = walk f w (walk f v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons i v ih => exact ih (f i x)

theorem start_mem {I X : Type*} (f : I → X → X) (x : X) : x ∈ reach f x := ⟨[],rfl⟩

theorem reach_one {I X : Type*} (f : I → X → X) (x : X) (i : I) : f i x∈reach f x := ⟨[i],rfl⟩

theorem reach_comp {I X : Type*} {f : I → X → X} {x y z : X} (hy : y∈reach f x) (hz : z∈reach f y) :
    z∈reach f x := by
  obtain ⟨v,rfl⟩ := hy; obtain ⟨w,rfl⟩ := hz
  exact ⟨v++w,walk_append f v w x⟩

theorem walk_cont {I X : Type*} [TopologicalSpace X] {f : I → X → X} (hf : ∀ i, Continuous (f i))
    (w : List I) : Continuous (walk f w) := by
  induction w with
  | nil => exact continuous_id
  | cons i w ih => exact ih.comp (hf i)

theorem closed_orbit {I X : Type*} [TopologicalSpace X] {f : I → X → X} (hf : ∀ i, Continuous (f i))
    {x y : X} (hy : y∈closure (reach f x)) : closure (reach f y) ⊆ closure (reach f x) := by
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨w,rfl⟩
  have H : MapsTo (walk f w) (reach f x) (reach f x) := fun z hz => reach_comp hz ⟨w,rfl⟩
  exact (H.closure (walk_cont hf w)) hy

theorem reach_mono {I J X : Type*} {f : I → X → X} {g : J → X → X}
    (h : ∀ i x, f i x ∈ reach g x) (x : X) : reach f x ⊆ reach g x := by
  rintro _ ⟨w,rfl⟩
  induction w generalizing x with
  | nil => exact start_mem g x
  | cons i w ih => exact reach_comp (h i x) (ih (f i x))

theorem scaled_reach {I X : Type*} (F : I → ℝ → X → X) (x : X) :
    reach (fixed (fun (j : I×ℝ) t => F j.1 (t*j.2))) x=reach (free F) x := by
  have eq : fixed (fun (j : I×ℝ) t => F j.1 (t*j.2)) = free F := by
    funext j; simp [fixed,free]
  rw [eq]

theorem closure_criterion {I X : Type*} [TopologicalSpace X] {F : I → ℝ → X → X}
    (hc : ∀ i, Continuous (F i 1)) (access : ∀ x, reach (free F) x=univ) :
    (∀ x, Dense (reach (fixed F) x)) ↔
      ∀ i t x, F i t x ∈ closure (reach (fixed F) x) := by
  constructor
  · intro h i t x; exact h x _
  · intro h x z
    obtain ⟨w,hw⟩ : z∈reach (free F) x := by rw [access]; trivial
    subst z
    induction w generalizing x with
    | nil => exact subset_closure (start_mem _ x)
    | cons j w ih =>
      exact closed_orbit hc (h j.1 j.2 x) (ih (F j.1 j.2 x))

theorem countable_reach {I X : Type*} [Countable I] (f : I → X → X) (x : X) :
    (reach f x).Countable := Set.countable_range _
end OMA.S_mo_419641.Proof
end

noncomputable section
namespace OMA.S_mo_419641.Proof
open Set
open scoped Manifold ContDiff
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

theorem segment_unit (D : Set ((x : M) → TangentSpace I x))
    (hD : ∀ a : ℝ, ∀ v∈D, a • v∈D) (x y : M) :
    (∃ a : ℝ, segment I D a x y) ↔ segment I D 1 x y := by
  refine ⟨?_,fun h => ⟨1,h⟩⟩
  rintro ⟨a,v,γ,hv,hγ,h0,ha⟩
  refine ⟨a • v,fun t => γ (t*a),hD a v hv,(hγ.comp_mul a).mono ?_,by simpa using h0,by simpa using ha⟩
  intro t ht
  have ht' : 0≤t ∧ t≤1 := by simpa [uIcc_of_le zero_le_one] using ht
  change t*a∈uIcc 0 a
  rcases le_total 0 a with h|h
  · rw [uIcc_of_le h]; exact ⟨mul_nonneg ht'.1 h,by simpa using mul_le_mul_of_nonneg_right ht'.2 h⟩
  · rw [uIcc_of_ge h]; exact ⟨by simpa using mul_le_mul_of_nonpos_right ht'.2 h,mul_nonpos_of_nonneg_of_nonpos ht'.1 h⟩

theorem segment_chain (D : Set ((x : M) → TangentSpace I x))
    (hD : ∀ a : ℝ, ∀ v∈D, a • v∈D) (x y : M) :
    Relation.ReflTransGen (fun u v => ∃ a : ℝ, segment I D a u v) x y ↔
      Relation.ReflTransGen (segment I D 1) x y := by
  have eq : (fun u v => ∃ a : ℝ, segment I D a u v) = segment I D 1 := by
    funext u v; exact propext (segment_unit I D hD u v)
  rw [eq]
end OMA.S_mo_419641.Proof
end

noncomputable section
namespace OMA.S_mo_419641.Proof
open Set Filter Metric Function
open scoped Topology

theorem nat_samples {p a : ℝ} [Fact (0<p)] (h : Irrational (a/p)) :
    DenseRange (fun n : ℕ => n • (a:AddCircle p)) := by
  let A := (a:AddCircle p)
  have hz : DenseRange (fun k : ℤ => k • A) := AddCircle.denseRange_zsmul_coe_iff.mpr h
  apply Metric.denseRange_iff.mpr
  intro z ε he
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun k : ℤ => ball (k • A) ε) (fun _ => isOpen_ball)
    (fun u _ => by
      obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp hz u ε he
      exact mem_iUnion.mpr ⟨k,hk⟩)
  let B := ∑ k∈S, k.natAbs
  obtain ⟨k,hk,distk⟩ := mem_iUnion₂.mp (hS (show z - (B:ℤ) • A ∈ univ from mem_univ _))
  have b : k.natAbs ≤ B := Finset.single_le_sum (fun j _ => Nat.zero_le j.natAbs) hk
  let n := (k+(B:ℤ)).toNat
  have en : (n:ℤ)=k+B := by dsimp [n]; omega
  refine ⟨n,?_⟩
  change dist z (n • A) < ε
  have ee : n • A = k • A + (B:ℤ) • A := by
    calc
      _ = (n:ℤ) • A := by simp
      _ = _ := by rw [en,add_zsmul]
  rw [ee,← dist_sub_right (c:=(B:ℤ) • A)]
  simpa only [add_sub_cancel_right] using (show dist (z-(B:ℤ) • A) (k • A)<ε from distk)

theorem samples_iff {p a : ℝ} [Fact (0<p)] :
    DenseRange (fun n : ℕ => n • (a:AddCircle p)) ↔ Irrational (a/p) := by
  refine ⟨?_,nat_samples⟩
  intro h; apply AddCircle.denseRange_zsmul_coe_iff.mp
  apply h.mono
  rintro _ ⟨n,rfl⟩; exact ⟨(n:ℤ),by simp⟩
end OMA.S_mo_419641.Proof
end

noncomputable section
namespace OMA.S_mo_419641.Proof
open Set Filter Function
open scoped Topology

theorem integer_samples {I X : Type*} {F : I → ℝ → X → X} (laws : FlowFamily F)
    (i : I) (x : X) (n : ℕ) : F i n x∈reach (fixed F) x := by
  induction n with
  | zero => simpa [laws.1] using start_mem (fixed F) x
  | succ n ih =>
    have eq : F i (n+1 : ℕ) x = F i 1 (F i n x) := by
      push_cast; rw [add_comm,laws.2]
    rw [eq]; exact reach_comp ih (reach_one (fixed F) _ i)

theorem periodic_dense {I X : Type*} [TopologicalSpace X] {F : I → ℝ → X → X}
    (laws : FlowFamily F) (hc : ∀ i, Continuous (F i 1))
    (ht : ∀ i x, Continuous (fun t => F i t x))
    (per : ∀ i, ∃ p : ℝ, 0<p ∧ Irrational (1/p) ∧ ∀ x, Periodic (fun t => F i t x) p)
    (all : ∀ x, reach (free F) x=univ) : ∀ x, Dense (reach (fixed F) x) := by
  apply (closure_criterion hc all).2
  intro i t x
  obtain ⟨p,hp,hir,hp'⟩ := per i
  letI : Fact (0<p) := ⟨hp⟩
  let f : AddCircle p → X := (hp' x).lift
  have cf : Continuous f := by
    exact (ht i x).quotient_lift _
  have dense := nat_samples hir
  have map : MapsTo f (range (fun n : ℕ => n • ((1:ℝ):AddCircle p))) (reach (fixed F) x) := by
    rintro y ⟨n,rfl⟩
    have eq : n • ((1:ℝ):AddCircle p) = ((n:ℝ):AddCircle p) := by rw [← AddCircle.coe_nsmul]; simp
    change f (n • ((1:ℝ):AddCircle p)) ∈ _
    rw [eq]; exact integer_samples laws i x n
  exact (map.closure cf) (dense (t:AddCircle p))
end OMA.S_mo_419641.Proof
end

noncomputable section
namespace OMA.S_mo_419641.Proof
open Set Filter Function
open scoped Topology

theorem axis_steps (a b : ℝ) (x : Torus) :
    reach (fixed (axis a b)) x =
      range (fun mn : ℕ×ℕ => (x.1+mn.1 • (a:C),x.2+mn.2 • (b:C))) := by
  let f := fixed (axis a b)
  ext z; constructor
  · rintro ⟨w,rfl⟩
    induction w generalizing x with
    | nil => exact ⟨(0,0),by simp [walk]⟩
    | cons i w ih =>
      obtain ⟨⟨m,n⟩,h⟩ := ih (f i x)
      cases i
      · exact ⟨(m+1,n),by simpa [f,fixed,axis,walk,succ_nsmul,add_assoc,add_comm,add_left_comm] using h⟩
      · exact ⟨(m,n+1),by simpa [f,fixed,axis,walk,succ_nsmul,add_assoc,add_comm,add_left_comm] using h⟩
  · rintro ⟨⟨m,n⟩,rfl⟩
    have H (k : ℕ) (i : Bool) (z : Torus) : (f i)^[k] z ∈ reach f z := by
      induction k with
      | zero => exact start_mem f z
      | succ k ih => rw [Function.iterate_succ_apply']; exact reach_comp ih (reach_one f _ i)
    have X (m : ℕ) (z : Torus) : (f false)^[m] z = (z.1+m • (a:C),z.2) := by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply',ih]; simp [f,fixed,axis,succ_nsmul,add_assoc]
    have Y (n : ℕ) (z : Torus) : (f true)^[n] z = (z.1,z.2+n • (b:C)) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [f,fixed,axis,succ_nsmul,add_assoc]
    simpa only [X,Y] using reach_comp (H m false x) (H n true ((f false)^[m] x))

theorem axis_dense (a b : ℝ) (x : Torus) : Dense (reach (fixed (axis a b)) x) ↔
    Irrational a ∧ Irrational b := by
  rw [axis_steps]
  let f := fun n : ℕ => x.1+n • (a:C)
  let g := fun n : ℕ => x.2+n • (b:C)
  change DenseRange (fun mn : ℕ×ℕ => (f mn.1,g mn.2)) ↔ _
  have shifted (z : C) (c : ℝ) : DenseRange (fun n : ℕ => z+n • (c:C)) ↔ Irrational c := by
    let equiv := Homeomorph.addLeft z
    constructor
    · intro h
      have hh := equiv.symm.surjective.denseRange.comp h equiv.symm.continuous
      change DenseRange (fun n : ℕ => -z+(z+n • (c:C))) at hh
      have hh' : DenseRange (fun n : ℕ => n • (c:C)) := by simpa [← add_assoc] using hh
      simpa using (samples_iff (p:=1) (a:=c)).mp hh'
    · intro h
      have hh := nat_samples (p:=1) (a:=c) (by simpa using h)
      exact equiv.surjective.denseRange.comp hh equiv.continuous
  constructor
  · intro h
    have h1 : DenseRange (fun mn : ℕ×ℕ => f mn.1) := (Prod.fst_surjective (α:=C) (β:=C)).denseRange.comp h continuous_fst
    have h2 : DenseRange (fun mn : ℕ×ℕ => g mn.2) := (Prod.snd_surjective (α:=C) (β:=C)).denseRange.comp h continuous_snd
    have df : DenseRange f := by
      apply h1.mono
      rintro u ⟨m,hm⟩
      exact ⟨m.1,hm⟩
    have dg : DenseRange g := by
      apply h2.mono
      rintro u ⟨m,hm⟩
      exact ⟨m.2,hm⟩
    exact ⟨(shifted _ _).1 df,(shifted _ _).1 dg⟩
  · rintro ⟨ha,hb⟩
    exact ((shifted _ _).2 ha).prodMap ((shifted _ _).2 hb)

theorem free_axis {a b : ℝ} (ha : a≠0) (hb : b≠0) (x : Torus) : reach (free (axis a b)) x=univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective (z.1-x.1)
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (z.2-x.2)
  refine ⟨[(false,u/a),(true,v/b)],?_⟩
  simp [walk,free,axis,ha,hb,show (u:C) = z.1-x.1 from hu,show (v:C) = z.2-x.2 from hv]
end OMA.S_mo_419641.Proof
end

noncomputable section
namespace OMA.S_mo_419641.Proof
open Set Filter Function
open scoped Topology

theorem grid_range {q : ℕ} (hq : 0<q) (x : Torus) :
    reach (fixed (axis (1/q) (1/q))) x=range (grid (q:=q) x) := by
  let A := ((1/(q:ℝ):ℝ):C)
  have ord : addOrderOf A=q := AddCircle.addOrderOf_period_div hq
  have eq (m : ℕ) : (m%q) • A=m • A := by
    apply nsmul_inj_mod.mpr
    rw [ord,Nat.mod_mod]
  rw [axis_steps]
  ext y; constructor
  · rintro ⟨⟨m,n⟩,rfl⟩
    exact ⟨(⟨m%q,Nat.mod_lt _ hq⟩,⟨n%q,Nat.mod_lt _ hq⟩),
      by change (x.1 + (m%q) • A, x.2 + (n%q) • A) = (x.1 + m • A, x.2 + n • A); rw [eq m,eq n]⟩
  · rintro ⟨⟨m,n⟩,rfl⟩; exact ⟨(m,n),rfl⟩

theorem grid_inj {q : ℕ} (hq : 0<q) (x : Torus) : Injective (grid (q:=q) x) := by
  let A := ((1/(q:ℝ):ℝ):C)
  have ord : addOrderOf A=q := AddCircle.addOrderOf_period_div hq
  have inj (m n : Fin q) (h : (m:ℕ) • A=(n:ℕ) • A) : m=n := by
    apply Fin.ext
    have H := nsmul_inj_mod.mp h
    simpa [ord,Nat.mod_eq_of_lt m.isLt,Nat.mod_eq_of_lt n.isLt] using H
  intro ⟨u,v⟩ ⟨w,z⟩ he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  exact Prod.ext (inj u w (add_left_cancel h1)) (inj v z (add_left_cancel h2))

theorem grid_card {q : ℕ} (hq : 0<q) (x : Torus) :
    (reach (fixed (axis (1/q) (1/q))) x).ncard=q^2 := by
  rw [grid_range hq,Set.ncard_range_of_injective (grid_inj hq x)]
  simp [Nat.card_eq_fintype_card,pow_two]
end OMA.S_mo_419641.Proof
end

open OMA.S_mo_419641 OMA.S_mo_419641.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_419641.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro E H M _ _ _ I _ _ D h x y; exact segment_chain I D h x y
  · intro I X _ F x; exact countable_reach (fixed F) x
  · intro I X _ F hc h; exact closure_criterion hc h
  · intro I X _ F; exact periodic_dense
  · intro a b x; exact ⟨fun ha hb => free_axis ha hb x,axis_steps a b x,axis_dense a b x⟩
  · intro q h x; exact ⟨grid_range h x,grid_card h x⟩
  · exact grid_card (q:=5) (by decide) 0
