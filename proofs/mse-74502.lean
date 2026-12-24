import OMAStatements.S_mse_74502

namespace Signed
open Set Filter Topology
abbrev L := ℕ → Fin 3
abbrev B := L × Bool
structure P (c : L → Fin 3) where
  s : Finset B
  coh : ∀ a ∈ s, ∀ b ∈ s, (a.2 = b.2 ↔ c a.1 = c b.1)
def pref (n : ℕ) (x : L) : Fin n → Fin 3 := fun i => x i
def code {c} (p : P c) (n : ℕ) : Set (Fin n → Fin 3) := (fun a : B => pref n a.1) '' (p.s : Set B)
def hood {c} (p : P c) (n : ℕ) : Set (P c) := {q | p.s ⊆ q.s ∧ code q n = code p n}
lemma shrink {c} {p : P c} {m n : ℕ} (h : m ≤ n) : hood p n ⊆ hood p m := by
  intro q hq
  refine ⟨hq.1, Set.Subset.antisymm ?_ (Set.image_mono hq.1)⟩
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨b,hb,he⟩ : pref n a.1 ∈ code p n := hq.2 ▸ ⟨a,ha,rfl⟩
  exact ⟨b,hb,funext fun i => congrFun he ⟨i,lt_of_lt_of_le i.2 h⟩⟩
instance {c} : TopologicalSpace (P c) where
  IsOpen U := ∀ p ∈ U, ∃ n, hood p n ⊆ U
  isOpen_univ := fun _ _ => ⟨0, Set.subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV p hp
    obtain ⟨n,hn⟩ := hU p hp.1
    obtain ⟨m,hm⟩ := hV p hp.2
    exact ⟨max n m, fun q hq => ⟨hn (shrink (le_max_left ..) hq),hm (shrink (le_max_right ..) hq)⟩⟩
  isOpen_sUnion := by
    rintro F hF p ⟨U,hU,hp⟩
    obtain ⟨n,hn⟩ := hF U hU p hp
    exact ⟨n, hn.trans (Set.subset_sUnion_of_mem hU)⟩
lemma hopen {c} (p : P c) (n) : IsOpen (hood p n) := by
  intro q hq
  exact ⟨n, fun r hr => ⟨hq.1.trans hr.1,hr.2.trans hq.2⟩⟩
lemma hmem {c} (p : P c) (n) : hood p n ∈ 𝓝 p := (hopen p n).mem_nhds ⟨Finset.Subset.rfl,rfl⟩

def sig {c} (p : P c) := (fun a : B => (c a.1,a.2)) '' (p.s : Set B)
lemma meet {c} (p q : P c) (n) (hs : sig p = sig q) (he : code p n = code q n) : (hood p n ∩ hood q n).Nonempty := by
  classical
  let s := p.s ∪ q.s
  have sub (a : B) (h : a ∈ s) : (c a.1,a.2) ∈ sig p := by
    rcases Finset.mem_union.mp h with h|h
    · exact ⟨a,h,rfl⟩
    · exact hs ▸ (show (c a.1,a.2) ∈ sig q from ⟨a,h,rfl⟩)
  let r : P c := ⟨s,by
    intro a ha b hb
    obtain ⟨v,hv,e⟩ := sub a ha
    obtain ⟨w,hw,f⟩ := sub b hb
    have := p.coh v hv w hw
    grind⟩
  have hr : code r n = code p n := by
    change _ '' (↑(p.s ∪ q.s) : Set B) = _
    simp only [Finset.coe_union, image_union]
    change code p n ∪ code q n = _
    simp [he]
  exact ⟨r,⟨Finset.subset_union_left,hr⟩,Finset.subset_union_right,hr.trans he⟩
lemma ccc {c} (F : Set (Set (P c))) (h : ∀ U ∈ F, IsOpen U ∧ U.Nonempty) (hd : F.PairwiseDisjoint id) : F.Countable := by
  classical
  choose p hp using fun U : F => (h U U.2).2
  choose n hn using fun U : F => (h U U.2).1 _ (hp U)
  let d (p : P c) (n : ℕ) := Encodable.encode (α := Finset (Fin n → Fin 3)) ((code p n).toFinite.toFinset)
  let k (U : F) := (n U, d (p U) (n U),sig (p U))
  apply Function.Injective.countable (f := k)
  intro U V hh
  obtain ⟨eqn,he,es⟩ := Prod.mk.inj hh |>.imp_right Prod.mk.inj
  change n U = n V at eqn
  change d (p U) (n U) = d (p V) (n V) at he
  rw [← eqn] at he
  have H : code (p U) (n U) = code (p V) (n U) := by simpa [d] using Encodable.encode_injective he
  by_contra hne
  obtain ⟨r,h1,h2⟩ := meet _ _ _ es H
  exact Set.disjoint_left.mp (hd U.2 V.2 (fun h => hne (Subtype.ext h))) (hn U h1) (hn V (eqn ▸ h2))

lemma isol (s : Finset B) : ∃ n, ∀ a ∈ s, ∀ b ∈ s, pref n a.1 = pref n b.1 → a.1 = b.1 := by
  classical
  let f (t : B × B) := PiNat.firstDiff t.1.1 t.2.1
  refine ⟨(s ×ˢ s).sup f + 1,fun a ha b hb h => ?_⟩
  by_contra hn
  have hl : f (a,b) ≤ (s ×ˢ s).sup f := Finset.le_sup (Finset.mem_product.mpr ⟨ha,hb⟩)
  exact PiNat.apply_firstDiff_ne hn (congrFun h ⟨f (a,b),Nat.lt_succ_of_le hl⟩)
def bad {c} (p q : P c) := ∃ a ∈ p.s, ∃ b ∈ q.s, a.1 = b.1 ∧ a.2 ≠ b.2
lemma stable {c} (p q : P c) : ∃ n, ∀ u ∈ hood p n, ∀ v ∈ hood q n, bad u v ↔ bad p q := by
  classical
  obtain ⟨n,hn⟩ := isol (p.s ∪ q.s)
  refine ⟨n,fun u hu v hv => ⟨?_,?_⟩⟩
  · rintro ⟨a,ha,b,hb,hab,hs⟩
    obtain ⟨i,hi,ei⟩ : pref n a.1 ∈ code p n := hu.2 ▸ ⟨a,ha,rfl⟩
    obtain ⟨j,hj,ej⟩ : pref n b.1 ∈ code q n := hv.2 ▸ ⟨b,hb,rfl⟩
    have hij := hn i (Finset.mem_union_left _ hi) j (Finset.mem_union_right _ hj) (ei.trans ((congrArg (pref n) hab).trans ej.symm))
    refine ⟨i,hi,j,hj,hij,?_⟩
    have := u.coh i (hu.1 hi) a ha
    have := v.coh j (hv.1 hj) b hb
    cases e : i.2 <;> cases f : j.2 <;> cases g : a.2 <;> cases h : b.2 <;> grind
  · rintro ⟨i,hi,j,hj,h⟩
    exact ⟨i,hu.1 hi,j,hv.1 hj,h⟩
lemma diag {c : L → Fin 3} : ∃ f : P c × P c → Set.Icc (0:ℝ) 1, Continuous f ∧ diagonal (P c) = {p | (f p).val = 0} := by
  classical
  letI := TopologicalSpace.metrizableSpaceMetric (ℕ → ℕ)
  let d (p : P c) (n : ℕ) := Encodable.encode (α := Finset (Fin n → Fin 3)) ((code p n).toFinite.toFinset)
  have hcd : Continuous d := continuous_pi fun n => continuous_iff_continuousAt.mpr fun p => by
    apply ContinuousAt.congr_of_eventuallyEq (f := fun _ => d p n) continuousAt_const
    filter_upwards [hmem p n] with q hq
    simp only [d,hq.2]
  let b (t : P c × P c) : ℝ := if bad t.1 t.2 then 1 else 0
  have hcb : Continuous b := continuous_iff_continuousAt.mpr fun (p,q) => by
    obtain ⟨n,hn⟩ := stable p q
    apply ContinuousAt.congr_of_eventuallyEq (f := fun _ => b (p,q)) continuousAt_const
    filter_upwards [prod_mem_nhds (hmem p n) (hmem q n)] with t ht
    simp only [b,hn _ ht.1 _ ht.2]
  let f (t : P c × P c) := min 1 (dist (d t.1) (d t.2) + b t)
  have bpos (t) : 0 ≤ b t := by dsimp [b]; split <;> norm_num
  refine ⟨fun t => ⟨f t, le_min zero_le_one (add_nonneg dist_nonneg (bpos t)),min_le_left ..⟩, Continuous.subtype_mk (continuous_const.min (((hcd.comp continuous_fst).dist (hcd.comp continuous_snd)).add hcb)) _, ?_⟩
  ext ⟨p,q⟩
  change p = q ↔ f (p,q) = 0
  constructor
  · rintro rfl
    have h : ¬ bad p p := by rintro ⟨a,ha,b,hb,e,ne⟩; exact ne ((p.coh _ ha _ hb).mpr (congrArg c e))
    simp [f,b,h]
  · intro h
    have e : dist (d p) (d q) + b (p,q) = 0 := by dsimp [f] at h; rcases le_total 1 (dist (d p) (d q) + b (p,q)) with hh|hh <;> simp_all only [min_eq_left, min_eq_right, one_ne_zero]
    have dd : d p = d q := dist_eq_zero.mp (by linarith [bpos (p,q),dist_nonneg (x := d p) (y := d q)])
    have nb : ¬ bad p q := by intro hb; simp [b,hb,dd] at e
    obtain ⟨n,hn⟩ := isol (p.s ∪ q.s)
    have eq : code p n = code q n := by simpa [d] using Encodable.encode_injective (congrFun dd n)
    have ex (a : B) (ha : a ∈ p.s) : a ∈ q.s := by
      obtain ⟨b,hb,he⟩ : pref n a.1 ∈ code q n := eq ▸ (show pref n a.1 ∈ code p n from ⟨a,ha,rfl⟩)
      have ee := hn _ (Finset.mem_union_right _ hb) _ (Finset.mem_union_left _ ha) he
      have es : a.2 = b.2 := by by_contra hh; exact nb ⟨a,ha,b,hb,ee.symm,hh⟩
      rwa [Prod.ext ee.symm es]
    have ey (b : B) (hb : b ∈ q.s) : b ∈ p.s := by
      obtain ⟨a,ha,he⟩ : pref n b.1 ∈ code p n := eq ▸ (show pref n b.1 ∈ code q n from ⟨b,hb,rfl⟩)
      have ee := hn _ (Finset.mem_union_left _ ha) _ (Finset.mem_union_right _ hb) he
      have es : a.2 = b.2 := by by_contra hh; exact nb ⟨a,ha,b,hb,ee,hh⟩
      rwa [← Prod.ext ee es]
    have es := Finset.Subset.antisymm (show p.s ⊆ q.s from fun _ h => ex _ h) (show q.s ⊆ p.s from fun _ h => ey _ h)
    cases p; cases q; congr

lemma colors : ∃ c : L → Fin 3, ∀ (U : Set L), IsOpen U → U.Nonempty → ∀ i, ¬ IsMeagre (U ∩ {x | c x = i}) := by
  classical
  let v := Ultrafilter.of Filter.atTop (α := ℕ)
  have hv (x : L) : ∃ i, ∀ᶠ n in (v : Filter ℕ), x n = i :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n => ⟨x n,rfl⟩)
  choose c hc using hv
  refine ⟨c, ?_⟩
  intro U ho ⟨x,hx⟩ i hm
  obtain ⟨_,⟨z,n,rfl⟩,_,hn⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => Fin 3)).exists_subset_of_mem_open hx ho
  let e (j : Fin 3) := Homeomorph.addRight (fun k : ℕ => if k < n then (0 : Fin 3) else j)
  have he (j) : IsMeagre (e j ⁻¹' (U ∩ {x | c x = i})) := hm.preimage_of_isOpenMap (e j).continuous (e j).isOpenMap
  apply not_isMeagre_of_isOpen (PiNat.isOpen_cylinder _ z n) ⟨z,PiNat.self_mem_cylinder z n⟩
  apply (isMeagre_iUnion he).mono
  intro y hy
  let j := i - c y
  refine mem_iUnion.mpr ⟨j, hn ?_, ?_⟩
  · intro k hk
    change y k + (if k < n then 0 else j) = z k
    simpa [hk] using hy k hk
  · have hlt : ∀ᶠ k in (v : Filter ℕ), n ≤ k := (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)
    obtain ⟨k,h1,h2,h3⟩ := ((hc (e j y)).and ((hc y).and hlt)).exists
    change y k + (if k < n then 0 else j) = c (e j y) at h1
    simp [not_lt.mpr h3,h2,j] at h1
    exact h1.symm

lemma generic {c : L → Fin 3} (hc : ∀ (U : Set L), IsOpen U → U.Nonempty → ∀ i, ¬ IsMeagre (U ∩ {x | c x = i})) (r : ℕ → L → ℕ) : ∃ a : L, ∀ m i, ∃ n, a ∈ closure {x | c x = i ∧ r m x = n} := by
  let S (p : ℕ × Fin 3) (n : ℕ) := {x : L | c x = p.2 ∧ r p.1 x = n}
  let V (p : ℕ × Fin 3) := ⋃ n, interior (closure (S p n))
  have d (p) : Dense (V p) := by
    rw [dense_iff_inter_open]
    intro U ho hne
    have ex : ∃ n, ¬ IsNowhereDense (U ∩ S p n) := by
      by_contra! H
      apply hc U ho hne p.2
      apply (isMeagre_iUnion fun n => (H n).isMeagre).mono
      intro x hx
      exact mem_iUnion.mpr ⟨r p.1 x,hx.1,hx.2,rfl⟩
    obtain ⟨n,hn⟩ := ex
    obtain ⟨w,hw⟩ := Set.nonempty_iff_ne_empty.mpr hn
    have hw' := mem_closure_iff.mp (interior_subset hw) _ isOpen_interior hw
    obtain ⟨y,hy,hyU,hyS⟩ := hw'
    have hV : y ∈ V p := mem_iUnion.mpr ⟨n, interior_mono (closure_mono inter_subset_right) hy⟩
    exact ⟨y,hyU,hV⟩
  obtain ⟨a,ha⟩ := (dense_iInter_of_isOpen (fun p => isOpen_iUnion fun n => isOpen_interior) d).nonempty
  refine ⟨a,fun m i => ?_⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp ha (m,i))
  exact ⟨n,interior_subset hn⟩

def one (c) (x : L) (s : Bool) : P c := ⟨{(x,s)}, by simp⟩
lemma bridge {c} {x y : L} {m n} (b : Bool) (h : c x ≠ c y) (e : pref m x = pref m y) (e' : pref n x = pref n y) : (hood (one c x b) m ∩ hood (one c y (!b)) n).Nonempty := by
  classical
  let p : P c := ⟨{(x,b),(y,!b)}, by simp [h,Ne.symm h]⟩
  refine ⟨p,⟨?_,?_⟩,?_,?_⟩ <;> simp [one,p,code,image_insert_eq,e,e']
lemma twins {c} (pick : ∀ r : ℕ → L → ℕ, ∃ a : L, ∀ m i, ∃ n, a ∈ closure {x | c x = i ∧ r m x = n}) {Y : Type} [MetricSpace Y] (g : P c → Y) (hg : Continuous g) (inj : Function.Injective g) : False := by
  classical
  let t x b := g (one c x b)
  let eps (m : ℕ) := 1 / ((m : ℝ) + 1)
  have pos (m) : 0 < eps m := by dsimp [eps]; positivity
  have ex (m x) : ∃ n, ∀ b, hood (one c x b) n ⊆ g ⁻¹' Metric.ball (t x b) (eps m) := by
    let U b := g ⁻¹' Metric.ball (t x b) (eps m)
    have h (b) := (show IsOpen (U b) from Metric.isOpen_ball.preimage hg) (one c x b) (Metric.mem_ball_self (pos m))
    choose n hn using h
    refine ⟨max (n true) (n false),fun b => ?_⟩
    cases b
    · exact (shrink (le_max_right ..)).trans (hn false)
    · exact (shrink (le_max_left ..)).trans (hn true)
  choose r hr using ex
  obtain ⟨a,ha⟩ := pick r
  have hne : t a true ≠ t a false := by
    intro h
    have := congrArg P.s (inj h)
    simpa [one] using this
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (div_pos (dist_pos.mpr hne) (by norm_num : (0:ℝ)<6))
  obtain ⟨u,hu⟩ := ha m (c a + 1)
  obtain ⟨v,hv⟩ := ha m (c a + 2)
  let N := max (r m a) (max u v)
  let C := PiNat.cylinder a N
  have memC : a ∈ C := PiNat.self_mem_cylinder a N
  have ho : IsOpen C := PiNat.isOpen_cylinder _ _ _
  obtain ⟨y,hy,cy,ry⟩ := mem_closure_iff.mp hu C ho memC
  obtain ⟨z,hz,cz,rz⟩ := mem_closure_iff.mp hv C ho memC
  have edge (x y : L) (hx : x ∈ C) (hy : y ∈ C) (rx : r m x ≤ N) (ry : r m y ≤ N) (h : c x ≠ c y) (b : Bool) : dist (t x b) (t y (!b)) < 2 * eps m := by
    have prefEq (k : ℕ) (hk : k ≤ N) : pref k x = pref k y := funext fun i => (hx i (lt_of_lt_of_le i.2 hk)).trans (hy i (lt_of_lt_of_le i.2 hk)).symm
    obtain ⟨p,hp,hq⟩ := bridge b h (prefEq _ rx) (prefEq _ ry)
    have h1 := Metric.mem_ball.mp (hr m x b hp)
    have h2 := Metric.mem_ball.mp (hr m y (!b) hq)
    change dist (g p) (t x b) < eps m at h1
    change dist (g p) (t y (!b)) < eps m at h2
    linarith [dist_triangle_left (t x b) (t y (!b)) (g p), dist_comm (g p) (t x b),dist_comm (g p) (t y (!b))]
  have ra : r m a ≤ N := le_max_left ..
  have r1 : r m y ≤ N := ry ▸ le_trans (le_max_left ..) (le_max_right ..)
  have r2 : r m z ≤ N := rz ▸ le_trans (le_max_right ..) (le_max_right ..)
  have c1 : c a ≠ c y := by rw [cy]; generalize c a = k; fin_cases k <;> decide
  have c2 : c y ≠ c z := by rw [cy,cz]; generalize c a = k; fin_cases k <;> decide
  have c3 : c z ≠ c a := by rw [cz]; generalize c a = k; fin_cases k <;> decide
  have A := edge a y memC hy ra r1 c1 true
  have B := edge y z hy hz r1 r2 c2 false
  have D := edge z a hz memC r2 ra c3 true
  change eps m < _ at hm
  simp only [Bool.not_true,Bool.not_false] at A B D
  linarith [dist_triangle (t a true) (t y false) (t z true), dist_triangle (t a true) (t z true) (t a false)]

lemma sepno {X : Type} [TopologicalSpace X] [Nonempty X] (di : ∃ f : X × X → Set.Icc (0:ℝ) 1, Continuous f ∧ diagonal X = {p | (f p).val = 0}) (nm : ∀ {Y : Type} [MetricSpace Y] (g : X → Y), Continuous g → Function.Injective g → False) : ¬ TopologicalSpace.SeparableSpace X := by
  intro hs
  obtain ⟨f,hf,hd⟩ := di
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq X
  letI := TopologicalSpace.metrizableSpaceMetric (ℕ → ℝ)
  apply nm (fun x n => (f (x,u n)).val)
  · exact continuous_pi fun _ => (continuous_subtype_val.comp hf).comp (continuous_id.prodMk continuous_const)
  · intro x y he
    have hC : IsClosed {z : X | f (x,z) = f (y,z)} := isClosed_eq (hf.comp (continuous_const.prodMk continuous_id)) (hf.comp (continuous_const.prodMk continuous_id))
    have hh : Set.range u ⊆ {z : X | f (x,z) = f (y,z)} := by rintro _ ⟨n,rfl⟩; exact Subtype.ext (congrFun he n)
    have e : f (x,y) = f (y,y) := hC.closure_subset_iff.mpr hh (hu y)
    apply (Set.ext_iff.mp hd (x,y)).mpr
    change (f (x,y)).val = 0
    rw [e]
    exact (Set.ext_iff.mp hd (y,y)).mp rfl

lemma diagAdapt {X : Type} [TopologicalSpace X] (di : ∃ f : X × X → Set.Icc (0:ℝ) 1, Continuous f ∧ diagonal X = {p | (f p).val = 0}) : OMA.S_mse_74502.HasZerosetDiagonal X := by
  obtain ⟨f,hf,hd⟩ := di
  refine ⟨⟨f,hf⟩, hd.trans ?_⟩
  ext p
  change (f p).val = 0 ↔ f p = 0
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
lemma nonSubAdapt {X : Type} [t : TopologicalSpace X] (nm : ∀ {Y : Type} [MetricSpace Y] (g : X → Y), Continuous g → Function.Injective g → False) : ¬ OMA.S_mse_74502.Submetrizable X := by
  rintro ⟨t', ht, hm⟩
  let m : MetricSpace X := @TopologicalSpace.metrizableSpaceMetric X t' hm
  apply @nm X m id _ Function.injective_id
  show @Continuous X X t t' id
  exact continuous_id_iff_le.mpr ht
end Signed

theorem OMA.solution : type_of% @OMA.S_mse_74502.main := by
  obtain ⟨c,hc⟩ := Signed.colors
  letI : Nonempty (Signed.P c) := ⟨Signed.one c (fun _ => 0) true⟩
  have nm {Y : Type} [MetricSpace Y] (g : Signed.P c → Y) : Continuous g → Function.Injective g → False :=
    Signed.twins (Signed.generic hc) g
  exact ⟨Signed.P c,inferInstance,Signed.ccc, Signed.sepno Signed.diag (fun g => nm g), Signed.diagAdapt Signed.diag, Signed.nonSubAdapt (fun g => nm g)⟩