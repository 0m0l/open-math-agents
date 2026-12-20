import OMAStatements.S_mo_296437
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.LinearAlgebra.Isomorphisms

open OMA.S_mo_296437 LinearMap Submodule

namespace Mo296437

variable {R : Type} [Ring R]
  {C D E : ℤ → Type}
  [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
  [∀ n, AddCommGroup (D n)] [∀ n, Module R (D n)]
  [∀ n, AddCommGroup (E n)] [∀ n, Module R (E n)]
  {d : ∀ n, C n →ₗ[R] C (n + 1)}
  {e : ∀ n, D n →ₗ[R] D (n + 1)}
  {u : ∀ n, E n →ₗ[R] E (n + 1)}
  {f : ∀ n, C n →ₗ[R] D n} {g : ∀ n, D n →ₗ[R] E n}

lemma chain (hf : IsCochainMap d e f) (hg : IsCochainMap e u g) :
    IsCochainMap d u (fun n => (g n).comp (f n)) := by
  intro n
  rw [← comp_assoc, hg, comp_assoc, hf, comp_assoc]

lemma compose (hf : IsCochainMap d e f) (hg : IsCochainMap e u g) (n : ℤ) :
    ⇑(inducedCoh (fun n => (g n).comp (f n)) (chain hf hg) n) =
      (inducedCoh g hg n) ∘ (inducedCoh f hf n) := by
  funext x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma quasi {hf : IsCochainMap d e f} {hg : IsCochainMap e u g}
    (qf : IsQuasiIso d e f hf) (qg : IsQuasiIso e u g hg) :
    IsQuasiIso d u (fun n => (g n).comp (f n)) (chain hf hg) := by
  intro n
  rw [compose hf hg]
  exact (qg n).comp (qf n)

lemma cancel {hf : IsCochainMap d e f} (hg : IsCochainMap e u g)
    (qf : IsQuasiIso d e f hf)
    (q : IsQuasiIso d u (fun n => (g n).comp (f n)) (chain hf hg)) :
    IsQuasiIso e u g hg := by
  intro n
  have h := q n
  rw [compose hf hg] at h
  exact (Function.Bijective.of_comp_iff (inducedCoh g hg n) (qf n)).mp h

lemma liftFinite {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] N) (hp : Function.Surjective p) (h : Module.Finite R N) :
    ∃ S : Submodule R M, Module.Finite R S ∧ Function.Surjective (p.comp S.subtype) := by
  obtain ⟨s, hs⟩ := h.fg_top
  choose t ht using hp
  refine ⟨span R (t '' (s : Set N)), Module.Finite.iff_fg.mpr
    (fg_span (s.finite_toSet.image t)), ?_⟩
  rw [← range_eq_top, range_comp, range_subtype, Submodule.map_span, Set.image_image]
  simpa only [ht, Set.image_id']

lemma square (hd : ∀ n, (d (n + 1)).comp (d n) = 0) (n) (x : C n) :
    d (n + 1) (d n x) = 0 := LinearMap.congr_fun (hd n) x

lemma qsub (L : ∀ n, Submodule R (C n))
    (hl : ∀ n, (L n).map (d n) ≤ L (n + 1))
    (hi : ∀ n, L (n + 1) ⊓ LinearMap.range (d n) ≤ (L n).map (d n))
    (hs : ∀ n, ∀ x : ker (d (n + 1)), ∃ y ∈ L (n + 1) ⊓ ker (d (n + 1)),
      y - x.val ∈ LinearMap.range (d n)) :
    IsQuasiIso (subDiff d L hl) d (fun n => (L n).subtype) (fun _ => rfl) := by
  intro n
  constructor
  · rw [← ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [mem_ker, inducedCoh, mapQ_apply, Submodule.Quotient.mk_eq_zero,
      mem_comap, subtype_apply, codRestrict_apply, comp_apply] at hq
    have hx : x.val.val ∈ LinearMap.range (d n) := hq
    obtain ⟨y, hy, he⟩ := hi n ⟨x.val.property, hx⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨y, hy⟩, Subtype.ext he⟩
  · intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, ⟨hy, hz⟩, he⟩ := hs n x
    let z : ker (subDiff d L hl (n + 1)) := ⟨⟨y, hy⟩, Subtype.ext (mem_ker.mp hz)⟩
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    change (Submodule.Quotient.mk (⟨y, hz⟩ : ker (d (n + 1))) : Coh d n) = _
    exact (Submodule.Quotient.eq _).mpr he

lemma qquot (hd : ∀ n, (d (n + 1)).comp (d n) = 0)
    (K : ∀ n, Submodule R (C n))
    (hk : ∀ n, (K n).map (d n) ≤ K (n + 1))
    (ha : ∀ n, K (n + 1) ⊓ ker (d (n + 1)) ≤ (K n).map (d n)) :
    (∀ n, (quotDiff d K hk (n + 1)).comp (quotDiff d K hk n) = 0) ∧
    IsQuasiIso d (quotDiff d K hk) (fun n => (K n).mkQ) (fun _ => rfl) := by
  constructor
  · intro n
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change (K _).mkQ (d (n+1) (d n x)) = 0
    rw [square hd, map_zero]
  intro n
  constructor
  · rw [← ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [mem_ker, inducedCoh, mapQ_apply, Submodule.Quotient.mk_eq_zero,
      mem_comap, subtype_apply, codRestrict_apply, comp_apply, mem_range] at hq
    obtain ⟨v, hv⟩ := hq
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have hy : d n y - x.val ∈ K (n+1) := (Submodule.Quotient.eq _).mp hv
    have hz : d n y - x.val ∈ ker (d (n+1)) := by
      rw [mem_ker, map_sub, square hd, mem_ker.mp x.property, sub_zero]
    obtain ⟨k, _, he⟩ := ha n ⟨hy,hz⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨y - k, show d n (y - k) = x.val by rw [map_sub, he, sub_sub_cancel]⟩
  · intro q
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have hx : d (n+1) x ∈ K (n+1+1) := (Submodule.Quotient.mk_eq_zero _).mp (mem_ker.mp hv)
    obtain ⟨k, hk', he⟩ := ha (n+1) ⟨hx, square hd _ x⟩
    let z : ker (d (n+1)) := ⟨x - k, by rw [mem_ker, map_sub, he, sub_self]⟩
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    simp only [inducedCoh, mapQ_apply]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change (K _).mkQ (x - k) = (K _).mkQ x
    rw [map_sub, show (K _).mkQ k = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hk', sub_zero]

lemma shift {A : ℤ → Type} (x : ∀ i : ℤ, A (i+1)) :
    ∃ y : ∀ i, A i, ∀ i, y (i+1) = x i := by
  have h : ∀ n, ∃ a : A n, ∀ i (e : i+1 = n), e ▸ x i = a := by
    intro n
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, (sub_add_cancel n 1).symm⟩
    refine ⟨x k, fun i e => ?_⟩
    have : i = k := by omega
    subst i
    rfl
  choose y hy using h
  exact ⟨y, fun i => (hy (i+1) i rfl).symm⟩

lemma build {A : ℤ → Type} (a : ∀ i, A i) (μ : ℤ → ℕ)
    (F : ∀ i, (∀ j, A j) → A i)
    (loc : ∀ i x y, (∀ j, μ j < μ i → x j = y j) → F i x = F i y) :
    ∃ x : ∀ i, A i, ∀ i, x i = F i x := by
  let G : ∀ i, (∀ j, μ j < μ i → A j) → A i :=
    fun i r => F i (fun j => if h : μ j < μ i then r j h else a j)
  let w := (measure μ).wf
  refine ⟨w.fix G, fun i => ?_⟩
  rw [WellFounded.fix_eq w G i]
  exact loc i _ _ (fun j h => dif_pos h)

abbrev FinSub (R M : Type) [Ring R] [AddCommGroup M] [Module R M] :=
  {S : Submodule R M // Module.Finite R S}

lemma downStep [IsNoetherianRing R] (n : ℤ) (hc : Module.Finite R (Coh d n))
    (T : FinSub R (C (n+1+1))) :
    ∃ S : FinSub R (C (n+1)),
      S.val.map (d (n+1)) ≤ T.val ∧
      T.val ⊓ LinearMap.range (d (n+1)) ≤ S.val.map (d (n+1)) ∧
      ∀ x : ker (d (n+1)), ∃ y ∈ S.val ⊓ ker (d (n+1)),
        y - x.val ∈ LinearMap.range (d n) := by
  let p := d (n+1)
  let B := T.val ⊓ LinearMap.range p
  have := T.property
  have hb : Module.Finite R B :=
    Module.Finite.of_injective (inclusion (show B ≤ T.val from inf_le_left))
      (inclusion_injective _)
  let U := B.comap p
  let v : U →ₗ[R] B := (p.comp U.subtype).codRestrict B (fun x => x.property)
  have hv : Function.Surjective v := by
    rintro ⟨y, hy, x, rfl⟩
    exact ⟨⟨x, hy, x, rfl⟩, rfl⟩
  obtain ⟨V, hV, hvs⟩ := liftFinite v hv hb
  let Z := ker p
  let I := (LinearMap.range (d n)).comap Z.subtype
  obtain ⟨W, hW, hws⟩ := liftFinite I.mkQ I.mkQ_surjective hc
  refine ⟨⟨V.map U.subtype ⊔ W.map Z.subtype, Module.Finite.iff_fg.mpr
    (((Module.Finite.iff_fg.mp hV).map _).sup ((Module.Finite.iff_fg.mp hW).map _))⟩, ?_, ?_, ?_⟩
  · rw [Submodule.map_sup]
    apply sup_le
    · rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
      exact x.property.1
    · rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
      change p x.val ∈ T.val
      rw [mem_ker.mp x.property]
      exact zero_mem _
  · intro y hy
    obtain ⟨x, hx⟩ := hvs ⟨y,hy⟩
    exact ⟨x.val.val, le_sup_left (a := V.map U.subtype) ⟨x.val, x.property, rfl⟩,
      congrArg Subtype.val hx⟩
  · intro x
    obtain ⟨y, hy⟩ := hws (I.mkQ x)
    refine ⟨y.val.val, ⟨?_, y.val.property⟩, (Submodule.Quotient.eq I).mp hy⟩
    exact (show W.map Z.subtype ≤ _ from le_sup_right) ⟨y.val,y.property,rfl⟩

lemma down [IsNoetherianRing R] (hd : ∀ n, (d (n+1)).comp (d n) = 0)
    (b : ℤ) (hb : ∀ n, b < n → Subsingleton (C n))
    (hc : ∀ n, Module.Finite R (Coh d n)) :
    ∃ (L : ∀ n, Submodule R (C n)) (hl : ∀ n, (L n).map (d n) ≤ L (n+1)),
      (∀ n, (subDiff d L hl (n+1)).comp (subDiff d L hl n) = 0) ∧
      (∀ n, Module.Finite R (L n)) ∧ (∀ n, b < n → Subsingleton (L n)) ∧
      ∃ hi : IsCochainMap (subDiff d L hl) d (fun n => (L n).subtype),
        IsQuasiIso (subDiff d L hl) d (fun n => (L n).subtype) hi := by
  let A := fun n => FinSub R (C n)
  choose step hstep using fun i => downStep i (hc i)
  obtain ⟨F, hF⟩ := shift (A := fun i => (∀ j, A j) → A i)
    (fun i x => step i (x (i+1+1)))
  obtain ⟨x, hx⟩ := build (A := A) (fun _ => ⟨⊥, Module.Finite.iff_fg.mpr fg_bot⟩)
    (fun i => (b-i).toNat) F (by
      intro i x y h
      obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, (sub_add_cancel i 1).symm⟩
      rw [hF]
      apply congrArg (step k)
      by_cases hk : b < k+1+1
      · have := hb _ hk
        exact Subsingleton.elim _ _
      · exact h _ (by omega))
  let L : ∀ i, Submodule R (C i) := fun i => (x i).val
  have hs (i : ℤ) : x (i+1) = step i (x (i+1+1)) := by rw [hx (i+1), hF]
  have hm (i : ℤ) : (L i).map (d i) ≤ L (i+1) ∧
      L (i+1) ⊓ LinearMap.range (d i) ≤ (L i).map (d i) := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, (sub_add_cancel i 1).symm⟩
    unfold L
    rw [hs k]
    exact ⟨(hstep k _).1, (hstep k _).2.1⟩
  let hl := fun i => (hm i).1
  refine ⟨L, hl, fun i => LinearMap.ext (fun y => Subtype.ext (square hd i y.val)),
    fun i => (x i).property, ?_, fun _ => rfl, qsub L hl (fun i => (hm i).2) ?_⟩
  · intro i hi
    have := hb i hi
    infer_instance
  · intro i
    unfold L
    rw [hs i]
    exact (hstep i _).2.2

variable {P : ∀ (M : Type) [AddCommGroup M] [Module R M], Prop}

lemma upStep (hp : IsSerreAndCPlus R P)
    (hd : ∀ n, (d (n+1)).comp (d n) = 0)
    (i : ℤ) (hc : P (Coh d i)) (S : {S : Submodule R (C i) // P (C i ⧸ S)}) :
    ∃ T : {T : Submodule R (C (i+1)) // P (C (i+1) ⧸ T)},
      S.val.map (d i) ≤ T.val ∧ T.val ⊓ ker (d (i+1)) ≤ S.val.map (d i) := by
  let Z := ker (d (i+1))
  let B := S.val.map (d i)
  have hz : B ≤ Z := by
    rintro _ ⟨x, _, rfl⟩
    exact square hd i x
  let J := B.comap Z.subtype
  let I := (LinearMap.range (d i)).comap Z.subtype
  have hji : J ≤ I := comap_mono LinearMap.map_le_range
  let N := I.map J.mkQ
  have hn : P N := by
    let v := (d i).codRestrict Z (square hd i)
    let w : C i →ₗ[R] N := (J.mkQ.comp v).codRestrict N
      (fun x => ⟨v x, ⟨x, rfl⟩, rfl⟩)
    have hw : S.val ≤ ker w := by
      intro x hx
      apply Subtype.ext
      exact (Submodule.Quotient.mk_eq_zero J).mpr (show v x ∈ J from ⟨x, hx, rfl⟩)
    let t := S.val.liftQ w hw
    have ht : Function.Surjective t := by
      rintro ⟨_, z, hz', rfl⟩
      obtain ⟨x, hx⟩ := hz'
      refine ⟨S.val.mkQ x, Subtype.ext ?_⟩
      exact congrArg J.mkQ (show v x = z from Subtype.ext hx)
    exact hp.2.1 _ _ (t.quotKerEquivOfSurjective ht) (hp.2.2.2.1 _ _ S.property)
  have hq : P ((Z ⧸ J) ⧸ N) :=
    hp.2.1 _ _ (quotientQuotientEquivQuotient J I hji).symm hc
  obtain ⟨T, ht, he, ht'⟩ := hp.2.2.2.2.2 _ Z B hz (hp.2.2.2.2.1 _ N hn hq)
  exact ⟨⟨T, ht'⟩, ht, he.le⟩

lemma up (hp : IsSerreAndCPlus R P)
    (hd : ∀ n, (d (n+1)).comp (d n) = 0)
    (b : ℤ) (hb : ∀ n, n < b → Subsingleton (C n))
    (hc : ∀ n, P (Coh d n)) :
    ∃ (K : ∀ n, Submodule R (C n)) (hk : ∀ n, (K n).map (d n) ≤ K (n+1)),
      (∀ n, (quotDiff d K hk (n+1)).comp (quotDiff d K hk n) = 0) ∧
      (∀ n, P (C n ⧸ K n)) ∧ (∀ n, n < b → Subsingleton (C n ⧸ K n)) ∧
      ∃ hπ : IsCochainMap d (quotDiff d K hk) (fun n => (K n).mkQ),
        IsQuasiIso d (quotDiff d K hk) (fun n => (K n).mkQ) hπ := by
  let A := fun i => {S : Submodule R (C i) // P (C i ⧸ S)}
  choose step hstep using fun i => upStep hp hd i (hc i)
  obtain ⟨F, hF⟩ := shift (A := fun i => (∀ j, A j) → A i)
    (fun i x => step i (x i))
  obtain ⟨x, hx⟩ := build (A := A) (fun i => ⟨⊤, hp.1 _ (by simp)⟩)
    (fun i => (i-b).toNat) F (by
      intro i x y h
      obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, (sub_add_cancel i 1).symm⟩
      rw [hF]
      apply congrArg (step k)
      by_cases hk : k < b
      · have := hb _ hk
        exact Subsingleton.elim _ _
      · exact h _ (by omega))
  let K : ∀ i, Submodule R (C i) := fun i => (x i).val
  have hm (i : ℤ) : (K i).map (d i) ≤ K (i+1) ∧
      K (i+1) ⊓ ker (d (i+1)) ≤ (K i).map (d i) := by
    unfold K
    rw [hx (i+1), hF]
    exact hstep i (x i)
  let hk := fun i => (hm i).1
  obtain ⟨hd', hq⟩ := qquot hd K hk (fun i => (hm i).2)
  refine ⟨K, hk, hd', fun i => (x i).property, ?_, fun _ => rfl, hq⟩
  intro i hi
  have := hb i hi
  infer_instance

def Cut (d : ∀ i, C i →ₗ[R] C (i+1)) (m : ℤ) (K : ∀ i, Submodule R (C i)) :=
  ∀ i, K (i+1) = if i+1 ≤ m then ⊤ else if i ≤ m then LinearMap.range (d i) else ⊥

variable {m : ℤ} {K : ∀ i, Submodule R (C i)}

lemma low (h : Cut d m K) (i : ℤ) (hi : i ≤ m) : K i = ⊤ := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, (sub_add_cancel i 1).symm⟩
  rw [h k, if_pos hi]

lemma high (h : Cut d m K) (i : ℤ) (hi : ¬ i ≤ m) : K (i+1) = ⊥ := by
  rw [h i, if_neg (by omega), if_neg hi]

lemma truncateC (hd : ∀ n, (d (n+1)).comp (d n) = 0)
    (m b : ℤ) (hf : ∀ i, Module.Finite R (C i))
    (hb : ∀ i, b < i → Subsingleton (C i))
    (hc : ∀ i, i+1 ≤ m → Subsingleton (Coh d i)) :
    ∃ (K : ∀ i, Submodule R (C i)) (hk : ∀ i, (K i).map (d i) ≤ K (i+1)),
      (∀ i, (quotDiff d K hk (i+1)).comp (quotDiff d K hk i) = 0) ∧
      (∀ i, Module.Finite R (C i ⧸ K i)) ∧
      (∀ i, i ≤ m ∨ b < i → Subsingleton (C i ⧸ K i)) ∧ Cut d m K ∧
      IsQuasiIso d (quotDiff d K hk) (fun i => (K i).mkQ) (fun _ => rfl) := by
  obtain ⟨K, h⟩ := shift (A := fun i => Submodule R (C i))
    (fun i => if i+1 ≤ m then ⊤ else if i ≤ m then LinearMap.range (d i) else ⊥)
  have ht : Cut d m K := h
  have hk (i) : (K i).map (d i) ≤ K (i+1) := by
    by_cases hi : i ≤ m
    · rw [h i, if_pos hi]
      split
      · exact le_top
      · exact LinearMap.map_le_range
    rw [high ht i hi]
    obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, (sub_add_cancel i 1).symm⟩
    rw [h k, if_neg hi]
    split
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact square hd k x
    · simp
  have ha (i) : K (i+1) ⊓ ker (d (i+1)) ≤ (K i).map (d i) := by
    by_cases hi : i ≤ m
    · rw [low ht i hi, Submodule.map_top, h i, if_pos hi]
      split
      · next hle =>
          have := hc i hle
          intro x hx
          let z : ker (d (i+1)) := ⟨x, hx.2⟩
          have hz : (Submodule.Quotient.mk z : Coh d i) = 0 := Subsingleton.elim _ _
          have hz' := (Submodule.Quotient.mk_eq_zero _).mp hz
          exact hz'
      · exact inf_le_left
    rw [high ht i hi, bot_inf_eq]
    exact bot_le
  obtain ⟨hd', hq⟩ := qquot hd K hk ha
  refine ⟨K, hk, hd', fun i => Module.Finite.quotient R (K i), ?_, ht, hq⟩
  rintro i (hi | hi)
  · simp [low ht i hi]
  · have := hb i hi
    infer_instance

lemma descend (ht : Cut d m K) (hb : ∀ i, i ≤ m → Subsingleton (D i))
    (hf : IsCochainMap d e f) (i : ℤ) : K i ≤ ker (f i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, (sub_add_cancel i 1).symm⟩
  by_cases hk : k ≤ m
  · rw [ht k, if_pos hk]
    split
    · next h =>
        have := hb _ h
        exact fun _ _ => mem_ker.mpr (Subsingleton.elim _ _)
    · rintro _ ⟨x,rfl⟩
      have := hb k hk
      have he : e k (f k x) = f (k+1) (d k x) := LinearMap.congr_fun (hf k) x
      rw [mem_ker, ← he, Subsingleton.elim (f k x) 0, map_zero]
  rw [high ht k hk]
  exact bot_le

lemma liftChain (hk : ∀ i, (K i).map (d i) ≤ K (i+1))
    (hf : IsCochainMap d e f) (h : ∀ i, K i ≤ ker (f i)) :
    IsCochainMap (quotDiff d K hk) e (fun i => (K i).liftQ (f i) (h i)) := by
  intro i
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact LinearMap.congr_fun (hf i) x

lemma finCoh [IsNoetherianRing R] (h : ∀ i, Module.Finite R (D i))
    {hf : IsCochainMap d e f} (q : IsQuasiIso d e f hf) (i) :
    Module.Finite R (Coh d i) := by
  have : Module.Finite R (Coh e i) := by unfold Coh; infer_instance
  exact Module.Finite.equiv (LinearEquiv.ofBijective _ (q i)).symm

lemma zeroCoh {hf : IsCochainMap d e f} (q : IsQuasiIso d e f hf)
    (i) (hz : Subsingleton (Coh e i)) : Subsingleton (Coh d i) :=
  ⟨fun _ _ => (q i).1 (Subsingleton.elim _ _)⟩

end Mo296437

open Mo296437

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_296437.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _
    refine ⟨?_, ?_, ?_⟩
    · intro M _ _ N h
      exact ⟨inferInstance, Module.Finite.quotient R N⟩
    · intro M _ _ N h k
      exact Module.Finite.of_submodule_quotient N
    · intro M N _ _ _ _ p
      exact liftFinite p
  · intro R _ _
    refine ⟨?_, ?_, ?_⟩
    · intro C _ _ d hd
      exact down hd
    · intro X Y W _ _ _ _ _ _ dx dy dw hd b hx hw s hs f hf qs
      obtain ⟨L, hl, hdl, hfin, hb, hi, qi⟩ := down hd b hw (finCoh hx qs)
      exact ⟨L, hl, hdl, hfin, hb, hi, chain hi hs, chain hi hf, qi, quasi qi qs⟩
    · intro X Y W _ _ _ _ _ _ dx dy dw hd b hx hw f g s hs qs hh
      obtain ⟨L, hl, hdl, hfin, hb, hi, qi⟩ := down hd b hw (finCoh hx qs)
      obtain ⟨h, he⟩ := hh
      refine ⟨L, hl, hdl, hfin, hb, chain hi hs, quasi qi qs,
        fun i => (h i).comp (L (i+1)).subtype, fun i => ?_⟩
      exact LinearMap.ext (fun x => LinearMap.congr_fun (he i) x.val)
  · intro R _ _
    constructor
    · intro C _ _ d hd m b hb hz hc
      obtain ⟨L, hl, hdl, hfin, hbl, hi, qi⟩ := down hd b hb hc
      obtain ⟨K, hk, hdk, hfk, hbk, _, qk⟩ :=
        truncateC hdl m b hfin hbl (fun i h => zeroCoh qi i (hz i h))
      exact ⟨L, hl, K, hk, hdk, hfin, hfk, hbk, hi, fun _ => rfl, qi, qk⟩
    · intro X Y W _ _ _ _ _ _ dx dy dw hd m b hx hxm hym hw s hs f₁ f₂ g hg qs
      obtain ⟨L, hl, hdl, hfin, hbl, hi, qi⟩ := down hd b hw (finCoh hx qs)
      have ql := quasi qi qs
      obtain ⟨K, hk, hdk, hfk, hbk, ht, qk⟩ :=
        truncateC hdl m b hfin hbl (by
          intro i h
          apply zeroCoh ql i
          have := hxm _ h
          unfold Coh
          infer_instance)
      have hs' := liftChain hk (chain hi hs) (descend ht hxm (chain hi hs))
      have hg' := liftChain hk (chain hi hg) (descend ht hym (chain hi hg))
      refine ⟨L, hl, K, hk, hdk, hfk, hbk, _, _, hs', hg',
        Mo296437.cancel hs' qk ql, fun _ => rfl, fun _ => rfl, ?_⟩
      rintro ⟨h, he⟩
      have hh (i : ℤ) : K (i+1) ≤ ker ((h i).comp (L (i+1)).subtype) := by
        by_cases him : i ≤ m
        · have := hym i him
          exact fun _ _ => mem_ker.mpr (Subsingleton.elim _ _)
        · rw [high ht i him]
          exact bot_le
      refine ⟨fun i => (K (i+1)).liftQ _ (hh i), fun i => ?_⟩
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact LinearMap.congr_fun (he i) x.val
  · intro R _ P hp
    constructor
    · intro C _ _ d hd
      exact up hp hd
    · intro X Y W _ _ _ _ _ _ dx dy dw hd b hy hw s hs f₁ f₂ g hg qs
      have hc (i) : P (Coh dw i) := by
        apply hp.2.1 _ _ (LinearEquiv.ofBijective _ (qs i))
        exact hp.2.2.2.1 _ _ (hp.2.2.1 _ _ (hy (i+1)))
      obtain ⟨K, hk, hdk, hpk, hbk, hπ, qπ⟩ := up hp hd b hw hc
      refine ⟨K, hk, hdk, hpk, hbk, hπ, chain hs hπ, chain hg hπ, qπ, quasi qs qπ, ?_⟩
      rintro ⟨h, he⟩
      refine ⟨fun i => (K i).mkQ.comp (h i), fun i => ?_⟩
      apply LinearMap.ext
      intro x
      have H := congrArg (K (i+1)).mkQ (LinearMap.congr_fun (he i) x)
      rw [LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add] at H
      exact H
