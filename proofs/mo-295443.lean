import OMAStatements.S_mo_295443
noncomputable section
open Module OMA.S_mo_295443
private theorem geoCoordinates (K M : Type) [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (H : Submodule K (M →ₗ[K] K)) :
    ∃ e : H ≃ₗ[K] (Fin (finrank K H) → K), ∀ f g : H, f ≠ 0 → g ≠ 0 →
      (LinearMap.ker f.val = LinearMap.ker g.val ↔ ∃ c : Kˣ, e f = c • e g) := by
  let e := (show ∀ (T : Type) [AddCommGroup T] [Module K T] [FiniteDimensional K T],
      T ≃ₗ[K] (Fin (finrank K T) → K) from fun T _ _ _ => (Module.finBasis K T).equivFun) H
  refine ⟨e, ?_⟩
  intro f g _hf hg
  constructor
  · intro h
    obtain ⟨x, hx⟩ : ∃ x : M, g.val x ≠ 0 := by
      by_contra! h0
      apply hg
      apply Subtype.ext
      apply LinearMap.ext
      exact h0
    let y := (g.val x)⁻¹ • x
    have hy : g.val y = 1 := by
      rw [show y = (g.val x)⁻¹ • x from rfl, map_smul, smul_eq_mul, inv_mul_cancel₀ hx]
    have hn : f.val y ≠ 0 := by
      intro h0
      have hm : y ∈ LinearMap.ker f.val := LinearMap.mem_ker.mpr h0
      rw [h, LinearMap.mem_ker, hy] at hm
      exact one_ne_zero hm
    have he : f = f.val y • g := by
      apply Subtype.ext
      apply LinearMap.ext
      intro z
      change f.val z = (f.val y • g.val) z
      have hm : z - g.val z • y ∈ LinearMap.ker f.val := by
        rw [h, LinearMap.mem_ker, map_sub, map_smul, hy, smul_eq_mul, mul_one, sub_self]
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hm
      rw [LinearMap.smul_apply, smul_eq_mul, hm, mul_comm]
    refine ⟨Units.mk0 (f.val y) hn, ?_⟩
    rw [Units.smul_def]
    change e f = f.val y • e g
    exact (congrArg e he).trans (e.map_smul _ _)
  · rintro ⟨c, hc⟩
    rw [Units.smul_def, ← e.map_smul] at hc
    have he : f = (c : K) • g := e.injective hc
    rw [he]
    apply Submodule.ext
    intro z
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change ((c : K) • g.val) z = 0 ↔ g.val z = 0
    rw [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right c.ne_zero]

theorem geoProof (K : Type) [Field K] : Geometry K := by
  intro A M _ _ _ _ _ _ _ _
  refine ⟨?_, ?_, geoCoordinates K M (pointForms K A M)⟩
  · intro F _ _ _ _ π sur minimal
    let p := π.restrictScalars K
    let pull : pointForms K A M →ₗ[K] pointForms K A F :=
      { toFun := fun f => ⟨f.val.comp p, by
          intro a ha x
          change f.val (π (a • x)) = 0
          rw [map_smul]
          exact f.property a ha _⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have inj : Function.Injective pull := by
      intro f g h
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      obtain ⟨x,rfl⟩ := sur y
      exact LinearMap.congr_fun (congrArg Subtype.val h) x
    have onto : Function.Surjective pull := by
      intro g
      obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
      have hk : LinearMap.ker p ≤ LinearMap.ker g.val := by
        refine le_trans minimal (Submodule.span_le.mpr ?_)
        rintro _ ⟨a,ha,x,rfl⟩
        exact g.property a ha x
      have eq (x : F) : g.val (s (π x)) = g.val x := by
        apply sub_eq_zero.mp
        rw [← map_sub]
        apply hk
        rw [LinearMap.mem_ker, map_sub]
        exact sub_eq_zero.mpr (LinearMap.congr_fun hs (π x))
      have mem : g.val.comp s ∈ pointForms K A M := by
        intro a ha y
        obtain ⟨x,rfl⟩ := sur y
        rw [← map_smul, LinearMap.comp_apply, eq]
        exact g.property a ha x
      exact ⟨⟨g.val.comp s,mem⟩, Subtype.ext (LinearMap.ext eq)⟩
    exact ⟨LinearEquiv.ofBijective pull ⟨inj,onto⟩, fun _ _ => rfl⟩
  intro res f
  constructor
  · intro hf a x hx
    obtain ⟨c,hc⟩ := res a
    have h := hf _ hc x
    rw [sub_smul, algebraMap_smul, map_sub, map_smul f c, hx, smul_zero, sub_zero] at h
    exact h
  · intro stable a ha x
    by_contra ne
    let c := f x / f (a • x)
    let b := algebraMap K A c * a
    have hb : b ∈ IsLocalRing.maximalIdeal A := Ideal.mul_mem_left _ _ ha
    have hu := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits b hb
    have hz : f ((1 - b) • x) = 0 := by
      rw [sub_smul, one_smul, show b = algebraMap K A c * a from rfl,
        mul_smul, algebraMap_smul, map_sub, map_smul, smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ne).symm
    obtain ⟨u,he⟩ := hu
    have heq := stable (↑(u⁻¹) : A) _ hz
    rw [← mul_smul, ← he, Units.inv_mul, one_smul] at heq
    exact ne (stable a x heq)


private theorem cohomZero {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (d : V →ₗ[K] W) (B : Submodule K V)
    (hd : d = 0) (hb : B = ⊥) :
    Nonempty (MinRes.cohomology d B ≃ₗ[K] V) := by
  have h : B.comap (LinearMap.ker d).subtype = ⊥ := by
    apply bot_unique
    intro x hx
    rw [hb] at hx
    change x = 0
    exact Subtype.ext (show x.val = 0 from hx)
  exact ⟨(Submodule.quotEquivOfEqBot _ h).trans
    (LinearEquiv.ofTop _ (by rw [hd, LinearMap.ker_zero]))⟩

private theorem extProof (K : Type) [Field K] : ExtGeometry K := by
  intro A _ _ _ _ _ _ kill res R
  have forms (l : ℕ) : ∃ e : R.C l ≃ₗ[K] pointForms K A (R.F l).E,
      ∀ f x, (e f).val x = f x := by
    let p : R.C l →ₗ[K] pointForms K A (R.F l).E :=
      { toFun := fun f => ⟨f.restrictScalars K, by
          intro a ha x
          change f (a • x) = 0
          rw [map_smul, kill a ha]⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hinj : Function.Injective p := by
      intro f g he
      exact LinearMap.ext fun x => LinearMap.congr_fun (congrArg Subtype.val he) x
    have hsur : Function.Surjective p := by
      intro g
      have lin (a : A) (x : (R.F l).E) : g.val (a • x) = a • g.val x := by
        obtain ⟨c,hc⟩ := res a
        have h := g.property _ hc x
        have h' := kill _ hc (g.val x)
        rw [sub_smul, algebraMap_smul, map_sub, map_smul g.val c, sub_eq_zero] at h
        rw [sub_smul, algebraMap_smul, sub_eq_zero] at h'
        exact h.trans h'.symm
      exact ⟨{ toFun := g.val, map_add' := g.val.map_add, map_smul' := lin }, rfl⟩
    exact ⟨LinearEquiv.ofBijective p ⟨hinj,hsur⟩, fun _ _ => rfl⟩
  have dz (l : ℕ) : R.delta l = 0 := by
    obtain ⟨e,he⟩ := forms l
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    have hk : LinearMap.ker ((R.cover l).restrictScalars K) ≤ LinearMap.ker (e f).val := by
      refine le_trans (R.minimal l) (Submodule.span_le.mpr ?_)
      rintro _ ⟨a,ha,z,rfl⟩
      exact (e f).property a ha z
    change f (R.inc l (R.cover (l+1) x)) = 0
    rw [← he]
    apply hk
    change R.inc l (R.cover (l+1) x) ∈ LinearMap.ker (R.cover l)
    rw [← R.exactness l]
    exact ⟨_,rfl⟩
  intro l
  have bz : R.boundaries l = ⊥ := by
    cases l with
    | zero => rfl
    | succ i => rw [MinRes.boundaries, dz, LinearMap.range_zero]
  obtain ⟨u⟩ := cohomZero _ _ (dz l) bz
  obtain ⟨v,_⟩ := forms l
  obtain ⟨pull,stable,coords⟩ := geoProof K A (R.syz l).E
  obtain ⟨w,_⟩ := pull (R.F l).E (R.cover l) (R.onto l) (R.minimal l)
  let e : R.Ext l ≃ₗ[K] pointForms K A (R.syz l).E := (u.trans v).trans w.symm
  refine ⟨dz l,bz,e,?_,?_⟩
  · intro x y hx hy
    obtain ⟨b,hb⟩ := coords
    rw [Projectivization.mk_eq_mk_iff, hb _ _ (e.map_ne_zero_iff.mpr hx) (e.map_ne_zero_iff.mpr hy)]
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨c, by simp only [Units.smul_def, map_smul]⟩
    · rintro ⟨c,hc⟩
      refine ⟨c, e.injective (b.injective ?_)⟩
      rw [Units.smul_def] at hc ⊢
      rw [map_smul, map_smul, hc]
  · intro f hf
    rw [← stable res f]
    constructor
    · intro hm
      obtain ⟨x,hx⟩ := e.surjective ⟨f,hm⟩
      refine ⟨x,?_,congrArg Subtype.val hx⟩
      intro he
      subst x
      rw [map_zero] at hx
      exact hf (congrArg Subtype.val hx.symm)
    · rintro ⟨x,_,rfl⟩
      exact (e x).property

namespace Ferm
variable {K : Type} [Field K] {n : ℕ}

/- The two invariants say that the constant term of a kernel element
vanishes, and that each variable alone can supply the socle coordinate.
Split V into ker Xᵢ and a complement via the projections Pᵢ and Qᵢ.
The free parameters tᵢ then give linear and quadratic coefficients
Pᵢ tᵢ and Qᵢ tᵢ, subject to just one W-valued equation total t = 0.
Projection of this kernel onto each factor is surjective by cancellation
in a different factor. This propagates the invariants indefinitely. -/
structure Step (K : Type) [Field K] (n : ℕ) where
  V : Vec K
  W : Vec K
  X : Fin n → V.E →ₗ[K] W.E
  Y : Fin n → V.E →ₗ[K] W.E
  detect : ∀ v, (∀ i, X i v = 0) → (∀ i, ∃ a, Y i v + X i a = 0) → v = 0
  onto : ∀ i w, ∃ a b, X i a = 0 ∧ Y i a + X i b = w

namespace Step
variable (d : Step K n)

def Q (i : Fin n) : d.V.E →ₗ[K] d.V.E :=
  let f := d.X i
  (f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict).choose.comp
    f.rangeRestrict

def P (i : Fin n) : d.V.E →ₗ[K] d.V.E := LinearMap.id - d.Q i

lemma XQ (i : Fin n) (v : d.V.E) : d.X i (d.Q i v) = d.X i v := by
  let f := d.X i
  have h := (f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict).choose_spec
  exact congrArg Subtype.val (LinearMap.congr_fun h (f.rangeRestrict v))

lemma Qzero (i : Fin n) {v : d.V.E} (h : d.X i v = 0) : d.Q i v = 0 := by
  have he : (d.X i).rangeRestrict v = 0 := Subtype.ext h
  simp [Q, he]

@[simp] lemma XP (i : Fin n) (v : d.V.E) : d.X i (d.P i v) = 0 := by
  simp [P, XQ]

lemma PQ (i : Fin n) (v : d.V.E) : d.P i v + d.Q i v = v := by
  simp [P]

lemma PP (i : Fin n) (v : d.V.E) : d.P i (d.P i v) = d.P i v := by
  exact sub_eq_self.mpr (d.Qzero i (d.XP i v))

@[simp] lemma PQzero (i : Fin n) (v : d.V.E) : d.P i (d.Q i v) = 0 := by
  have h := d.PQ i v
  have ht := congrArg (d.P i) h
  rw [map_add, PP, add_eq_left] at ht
  exact ht

def B (i : Fin n) : d.V.E →ₗ[K] d.W.E := (d.Y i).comp (d.P i) + d.X i

def total : (Fin n → d.V.E) →ₗ[K] d.W.E :=
  ∑ i, (d.B i).comp (LinearMap.proj i)

lemma total_apply (u : Fin n → d.V.E) : d.total u = ∑ i, d.B i (u i) := by
  simp [total, LinearMap.sum_apply]

lemma Bsurj (i : Fin n) : Function.Surjective (d.B i) := by
  intro w
  obtain ⟨a,b,h,e⟩ := d.onto i w
  refine ⟨a + d.Q i b, ?_⟩
  have ha : d.P i a = a := sub_eq_self.mpr (d.Qzero i h)
  simp [B, ha, h, XQ, e]

lemma oneTotal (i : Fin n) (v : d.V.E) : d.total (Pi.single i v) = d.B i v := by
  rw [total_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

lemma project [Nontrivial (Fin n)] (i : Fin n) (v : d.V.E) :
    ∃ t : LinearMap.ker d.total, t.val i = v := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨w,hw⟩ := d.Bsurj j (-d.B i v)
  refine ⟨⟨Pi.single i v + Pi.single j w, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, map_add, oneTotal, oneTotal, hw, add_neg_cancel]
  · simp [Pi.single_eq_of_ne (Ne.symm hj)]

def nextV : Vec K := { E := LinearMap.ker d.total }

def atI (i : Fin n) : d.nextV.E →ₗ[K] d.V.E :=
  (LinearMap.proj i).comp (LinearMap.ker d.total).subtype

def advance [Nontrivial (Fin n)] : Step K n where
  V := d.nextV
  W := d.V
  X i := (d.P i).comp (d.atI i)
  Y i := (d.Q i).comp (d.atI i)
  detect := by
    intro t hx hy
    apply Subtype.ext
    funext i
    obtain ⟨a,ha⟩ := hy i
    change d.Q i (d.atI i t) + d.P i (d.atI i a) = 0 at ha
    have h := congrArg (d.X i) ha
    rw [map_add, XQ, XP, map_zero, add_zero] at h
    have ht := d.PQ i (d.atI i t)
    rw [d.Qzero i h, add_zero] at ht
    exact ht.symm.trans (hx i)
  onto := by
    intro i w
    obtain ⟨a,ha⟩ := d.project i (d.Q i w)
    obtain ⟨b,hb⟩ := d.project i w
    refine ⟨a,b,?_ ,?_⟩
    · change d.P i (a.val i) = 0
      rw [ha, PQzero]
    · change d.Q i (a.val i) + d.P i (b.val i) = w
      have h := d.PQ i (d.Q i w)
      rw [PQzero, zero_add] at h
      rw [ha, hb, h, add_comm, PQ]

lemma rank [Nontrivial (Fin n)] :
    finrank K d.advance.V.E + finrank K d.W.E = n * finrank K d.V.E := by
  have sur : Function.Surjective d.total := by
    intro w
    let i := Classical.arbitrary (Fin n)
    obtain ⟨v,hv⟩ := d.Bsurj i w
    exact ⟨Pi.single i v, (d.oneTotal i v).trans hv⟩
  have h := d.total.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_pi_fintype] at h
  rw [add_comm]
  change finrank K d.W.E + finrank K (LinearMap.ker d.total) = _
  simpa using h

-- The common socle coordinate can be prescribed independently.
lemma lift [Nontrivial (Fin n)] (v : d.V.E) (a : Fin n → d.V.E) (w : d.W.E) :
    ∃ p, diff d.X d.Y p =
      (0, fun i => d.X i v, fun i => d.Y i v + d.X i (a i), w) := by
  let j := Classical.arbitrary (Fin n)
  obtain ⟨u,b,hu,hb⟩ := d.onto j (w - ∑ i, d.Y i (a i))
  refine ⟨(v, a + Pi.single j u, Pi.single j b, 0), ?_⟩
  have h1 : ∀ i, d.X i ((Pi.single j u : Fin n → d.V.E) i) = 0 := by
    intro i
    by_cases e : i = j
    · subst i
      simpa using hu
    · simp [Pi.single_eq_of_ne e]
  have h2 : ∑ i, (d.Y i ((Pi.single j u : Fin n → d.V.E) i) + d.X i ((Pi.single j b : Fin n → d.V.E) i)) =
      w - ∑ i, d.Y i (a i) := by
    rw [Finset.sum_eq_single j]
    · simpa using hb
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  simp only [diff, Pi.add_apply, map_add, h1, add_zero, add_assoc, Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib] at h2
  rw [h2]
  abel_nf

lemma exactNext [Nontrivial (Fin n)] (p : FF n d.V.E) :
    (∃ q, diff d.advance.X d.advance.Y q = p) ↔ diff d.X d.Y p = 0 := by
  constructor
  · rintro ⟨⟨t,a,b,c⟩,rfl⟩
    have ht : ∑ i, d.B i (d.atI i t) = 0 := by
      rw [← show d.total t.val = ∑ i, d.B i (d.atI i t) from d.total_apply _]
      exact t.property
    change diff d.X d.Y (0, fun i => d.P i (d.atI i t),
      fun i => d.Q i (d.atI i t) + d.P i (d.atI i (a i)),
      (diff d.advance.X d.advance.Y (t,a,b,c)).2.2.2) = 0
    simp only [diff, Prod.mk_eq_zero, map_zero, map_add, XP, XQ, add_zero]
    exact ⟨trivial,rfl,rfl,ht⟩
  · rintro h
    rcases p with ⟨v,a,b,c⟩
    simp only [diff, Prod.mk_eq_zero] at h
    obtain ⟨_,hx,hy,hs⟩ := h
    have hv := d.detect v (fun i => congrFun hx i) (fun i => ⟨a i, congrFun hy i⟩)
    subst v
    have ha : ∀ i, d.X i (a i) = 0 := fun i => by
      simpa using congrFun hy i
    let u := fun i => a i + d.Q i (b i)
    have hp : ∀ i, d.P i (u i) = a i := by
      intro i
      rw [show u i = a i + d.Q i (b i) from rfl, map_add, PQzero, add_zero]
      exact sub_eq_self.mpr (d.Qzero i (ha i))
    have hu : d.total u = 0 := by
      rw [total_apply]
      refine Eq.trans (Finset.sum_congr rfl ?_) hs
      intro i _
      change d.Y i (d.P i (u i)) + d.X i (u i) = _
      rw [hp]
      simp [u, ha, XQ]
    let t : LinearMap.ker d.total := ⟨u,hu⟩
    choose r hr using fun i => d.project i (b i)
    obtain ⟨p,hp'⟩ := d.advance.lift t r c
    refine ⟨p,hp'.trans ?_⟩
    refine Prod.ext rfl (Prod.ext (funext hp) (Prod.ext ?_ rfl))
    funext i
    change d.Q i (u i) + d.P i ((r i).val i) = b i
    have he := d.PQ i (u i)
    rw [hp, show u i = a i + d.Q i (b i) from rfl] at he
    rw [hr, add_left_cancel he, add_comm, PQ]
end Step

def first (K : Type) [Field K] (n : ℕ) : Step K n where
  V := { E := Fin n → K }
  W := { E := K }
  X i := LinearMap.proj i
  Y _ := 0
  detect := by
    intro v h _
    exact funext h
  onto := by
    intro i w
    exact ⟨0, fun _ => w, map_zero _, zero_add _⟩

lemma firstExact [Nontrivial (Fin n)] (p : FF n K) :
    (∃ q, diff (first K n).X (first K n).Y q = p) ↔ p.1 = 0 := by
  rcases p with ⟨v,a,b,c⟩
  constructor
  · rintro ⟨q,hq⟩
    exact (congrArg Prod.fst hq).symm
  · change v = 0 → _
    rintro rfl
    obtain ⟨q,hq⟩ := (first K n).lift a (fun i _ => b i) c
    exact ⟨q,hq.trans (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext (fun i => zero_add (b i))) rfl)))⟩

def chain (K : Type) [Field K] (n : ℕ) [Nontrivial (Fin n)] : ℕ → Step K n
  | 0 => first K n
  | l+1 => (chain K n l).advance

def ranks (K : Type) [Field K] (n : ℕ) [Nontrivial (Fin n)] (l : ℕ) :=
  finrank K (chain K n l).W.E

lemma resolution (K : Type) [Field K] (n : ℕ) [Nontrivial (Fin n)] :
    FermatRanks K n (ranks K n) := by
  refine ⟨fun l => (chain K n l).W, fun l => (chain K n l).X,
    fun l => (chain K n l).Y, fun _ => rfl, ?_, firstExact (K := K) (n := n), ?_⟩
  · intro l
    refine ⟨?_, fun f _ => map_zero f⟩
    unfold ranks
    rw [Module.finrank_linearMap, finrank_self, mul_one]
  exact fun l => (chain K n l).exactNext

lemma fibRanks (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 3)
    (h : ∀ l, a (l+2) + a l = 3 * a (l+1)) : ∀ l, a l = Nat.fib (2*l+2) := by
  intro l
  induction l using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more l ih jh =>
    have eq := h l
    rw [ih,jh] at eq
    have hf (m : ℕ) : Nat.fib (m+4) + Nat.fib m = 3 * Nat.fib (m+2) := by
      have h2 := Nat.fib_add_two (n := m)
      have h3 : Nat.fib (m+3) = Nat.fib (m+1) + Nat.fib (m+2) := Nat.fib_add_two (n := m+1)
      have h4 : Nat.fib (m+4) = Nat.fib (m+2) + Nat.fib (m+3) := Nat.fib_add_two (n := m+2)
      omega
    have hh := hf (2*l+2)
    rw [show 2*(l+2)+2 = 2*l+2+4 by omega]
    rw [show 2*(l+1)+2 = 2*l+2+2 by omega] at eq
    omega

lemma fourRanks (a : ℕ → ℕ) (h0 : a 0 = 1) (h1 : a 1 = 4)
    (h : ∀ l, a (l+2) + a l = 4 * a (l+1)) : ∀ l, a l = pell4 (l+1) := by
  intro l
  induction l using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more l ih jh =>
    have eq := h l
    rw [ih,jh] at eq
    rw [pell4]
    omega

-- This dimension calculation is independent of the resolution algorithm.
lemma sectionDimension (W V U : Vec K) (X Y : Fin 3 → U.E →ₗ[K] V.E)
    (s : TripleSection K W V U X Y) :
    finrank K U.E + finrank K W.E = 3 * finrank K V.E := by
  obtain ⟨T,e,blocks,_,_⟩ := s
  have sur : Function.Surjective T := by
    intro w
    obtain ⟨v,hv⟩ := blocks 0 w
    exact ⟨Pi.single (0 : Fin 3) v,hv⟩
  have h := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_pi_fintype] at h
  rw [e.finrank_eq, add_comm]
  simpa using h

lemma ternarySection [Nontrivial (Fin 3)] (d : Step K 3) :
    TripleSection K d.W d.V d.advance.V d.advance.X d.advance.Y := by
  refine ⟨d.total, LinearEquiv.refl K (LinearMap.ker d.total), ?_, ?_, ?_⟩
  · intro i w
    obtain ⟨v,hv⟩ := d.Bsurj i w
    exact ⟨v,(d.oneTotal i v).trans hv⟩
  · intro i u
    exact (d.PQ i (d.atI i u)).symm
  · exact fun i v => d.project i v

lemma threeGeometry (K : Type) [Field K] [Nontrivial (Fin 3)] :
    ThreeGeometry K (ranks K 3) := by
  constructor
  · exact ⟨fun l => (chain K 3 l).W, fun l => (chain K 3 l).X,
      fun l => (chain K 3 l).Y, fun _ => rfl, firstExact (K := K) (n := 3),
      fun l => (chain K 3 l).exactNext, fun l => ternarySection (chain K 3 l)⟩
  · intro l
    let d := chain K 3 l
    exact sectionDimension d.W d.V d.advance.V d.advance.X d.advance.Y (ternarySection d)

end Ferm

open Ferm
theorem OMA.solution : type_of% @OMA.S_mo_295443.main := by
  intro K _
  refine ⟨geoProof K, extProof K, ?_⟩
  intro n hn
  let inst : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,hn⟩,by simp⟩⟩
  have h0 : ranks K n 0 = 1 := finrank_self K
  have h1 : ranks K n 1 = n := by
    change finrank K (Fin n → K) = n
    simp
  have h : ∀ l, ranks K n (l+2) + ranks K n l = n * ranks K n (l+1) :=
    fun l => (chain K n l).rank
  refine ⟨ranks K n, resolution K n, h0,h1,h,?_,?_⟩
  · rintro rfl
    exact ⟨threeGeometry K, fibRanks _ h0 h1 (threeGeometry K).2⟩
  · rintro rfl
    exact fourRanks _ h0 h1 h
