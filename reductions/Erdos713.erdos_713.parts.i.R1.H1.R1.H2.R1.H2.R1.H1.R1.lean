import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Codegree tails, three-path support and record orders for the hexagon limit. -/

open Finset SimpleGraph
open scoped Classical

namespace UpperDegree

theorem cubic_edge_lower {x y D : ℝ} (hx : 0 < x) (hy : 0 < y) (hD : 0 ≤ D) :
    3 * D^2 - D^3 / x - D^3 / y ≤ x*y := by
  let t := Real.sqrt (x*y)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ts : t^2 = x*y := Real.sq_sqrt (mul_nonneg hx.le hy.le)
  have root : 2*t ≤ x+y := by
    by_contra! bad
    nlinarith [mul_pos (sub_pos.mpr bad) (show 0 < 2*t + (x+y) by positivity),
      sq_nonneg (x-y)]
  have fact : 0 ≤ (t-D)^2 * t * (t+2*D) := by positivity
  have iden : (t-D)^2 * t * (t+2*D) = (t^2)^2 + 2*D^3*t - 3*D^2*t^2 := by ring
  rw [iden,ts] at fact
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left root (show 0 ≤ D^3 by positivity)]

theorem inverse_sum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∑ d : G.Dart, (1:ℝ) / G.degree d.fst) ≤ Fintype.card V := by
  classical
  calc
    _ = ∑ v : V, ∑ d ∈ (univ.filter (fun d : G.Dart => d.fst=v)), (1:ℝ) / G.degree v := by
      rw [← sum_fiberwise_of_maps_to (g := fun d : G.Dart => d.fst)
        (s := univ) (t := univ) (fun _ _ => mem_univ _)
        (f := fun d : G.Dart => (1:ℝ) / G.degree d.fst)]
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro d hd
      rw [(mem_filter.mp hd).2]
    _ ≤ ∑ _ : V, (1:ℝ) := by
      apply sum_le_sum
      intro v _
      simp only [sum_const,nsmul_eq_mul]
      have hf : (univ.filter (fun d : G.Dart => d.fst=v)).card = G.degree v := by
        convert! G.dart_fst_fiber_card_eq_degree v using 3
      rw [hf]
      by_cases hz : G.degree v = 0
      · simp [hz]
      · simp [hz]
    _ = _ := by simp

theorem sidorenko_three {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (2*G.edgeFinset.card)^3 ≤
      (Fintype.card V)^2 * ∑ d : G.Dart, G.degree d.fst * G.degree d.snd := by
  classical
  by_cases hn : Fintype.card V = 0
  · haveI : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    have hz : G = ⊥ := Subsingleton.elim _ _
    simp [hz]
  let n : ℝ := Fintype.card V
  let m : ℝ := Fintype.card G.Dart
  let D := m/n
  have np : 0 < n := by unfold n; exact_mod_cast Nat.pos_of_ne_zero hn
  have dp : 0 ≤ D := by unfold D m; positivity
  have dn : D*n = m := div_mul_cancel₀ _ np.ne'
  have fi := inverse_sum G
  have si : (∑ d : G.Dart, (1:ℝ) / G.degree d.snd) ≤ n := by
    convert fi using 1
    exact Equiv.sum_comp ((Dart.symm_involutive (G := G)).toPerm _)
      (fun d : G.Dart => (1:ℝ) / G.degree d.fst)
  have posd {v w : V} (h : G.Adj v w) : 0 < (G.degree v : ℝ) := by
    exact_mod_cast (G.degree_pos_iff_exists_adj v).mpr ⟨w,h⟩
  have lm : ∀ d : G.Dart,
      3*D^2 - D^3*((1:ℝ)/G.degree d.fst) - D^3*((1:ℝ)/G.degree d.snd)
      ≤ (G.degree d.fst : ℝ)*G.degree d.snd := by
    intro d
    simpa only [← mul_div_assoc,mul_one] using
      (cubic_edge_lower (posd d.adj) (posd d.adj.symm) dp)
  have sm := sum_le_sum (s := univ) (fun d _ => lm d)
  simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at sm
  have aux : D^3*n ≤ ∑ d : G.Dart, (G.degree d.fst : ℝ)*G.degree d.snd := by
    change (∑ d : G.Dart, (1:ℝ) / G.degree d.fst) ≤ n at fi
    change 3*(m*D^2)-_ -_ ≤ _ at sm
    nlinarith only [sm, mul_le_mul_of_nonneg_left fi (pow_nonneg dp 3),
      mul_le_mul_of_nonneg_left si (pow_nonneg dp 3),congrArg (fun t => t*(3*D^2)) dn]
  have ans : m^3 ≤ n^2 * ∑ d : G.Dart, (G.degree d.fst : ℝ)*G.degree d.snd := by
    rw [← dn]
    nlinarith only [mul_le_mul_of_nonneg_left aux (sq_nonneg n)]
  unfold n m at ans
  rw [G.dart_card_eq_twice_card_edges] at ans
  exact_mod_cast ans

end UpperDegree

namespace UpperTurns

theorem no_six {V : Type*} {G : SimpleGraph V} (hf : (cycleGraph 6).Free G)
    {x a b y c d : V} (hn : [x,a,b,y,c,d].Nodup)
    (h1 : G.Adj x a) (h2 : G.Adj a b) (h3 : G.Adj b y)
    (h4 : G.Adj y c) (h5 : G.Adj c d) (h6 : G.Adj d x) : False := by
  apply hf
  refine ⟨⟨⟨[x,a,b,y,c,d].get, ?_⟩, hn.injective_get⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 |
            exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm |
            exact h5.symm | exact h6.symm | exact absurd hij (by decide)

theorem fork {V : Type*} {G : SimpleGraph V} (hf : (cycleGraph 6).Free G)
    {u v w w' z z' : V} (edge : G.Adj u v)
    (hvw : G.Adj v w) (hvw' : G.Adj v w') (huz : G.Adj u z) (huz' : G.Adj u z')
    (hzw : G.Adj z w) (hzw' : G.Adj z' w')
    (wn : w ≠ u) (wn' : w' ≠ u) (zn : z ≠ v) (zn' : z' ≠ v)
    (cn : ¬G.Adj u w) (cn' : ¬G.Adj u w') : w = w' ∨ z = z' := by
  by_contra! hh
  apply no_six hf (x := u) (a := z) (b := w) (y := v) (c := w') (d := z') _ huz hzw
    hvw.symm hvw' hzw'.symm huz'.symm
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true,not_false_eq_true]
  exact ⟨⟨huz.ne,wn.symm,edge.ne,wn'.symm,huz'.ne⟩,
    ⟨hzw.ne,zn,(fun h => cn' (h ▸ huz)),hh.2⟩,
    ⟨hvw.ne.symm,hh.1,(fun h => cn (h.symm ▸ huz'))⟩,
    ⟨hvw'.ne,zn'.symm⟩,hzw'.ne.symm⟩

theorem ambiguous_local {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) {u v : V} (uv : G.Adj u v) {K : ℕ}
    (hk : ∀ z ≠ v, G.Adj u z → ((G.neighborFinset v) ∩ (G.neighborFinset z)).card ≤ K) :
    ((G.neighborFinset v).filter (fun w => w ≠ u ∧ ¬G.Adj u w ∧
      ∃ z, z ≠ v ∧ G.Adj u z ∧ G.Adj z w)).card ≤ max 1 (K-1) := by
  classical
  let B := (G.neighborFinset v).filter (fun w => w ≠ u ∧ ¬G.Adj u w ∧
      ∃ z, z ≠ v ∧ G.Adj u z ∧ G.Adj z w)
  change B.card ≤ _
  by_cases small : B.card ≤ 1
  · exact small.trans (le_max_left _ _)
  have unpack (w : V) (hw : w ∈ B) : G.Adj v w ∧ w ≠ u ∧ ¬G.Adj u w ∧
      ∃ z, z ≠ v ∧ G.Adj u z ∧ G.Adj z w := by
    simpa only [B,mem_filter,mem_neighborFinset] using hw
  obtain ⟨w,hw,w',hw',ne⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
  obtain ⟨vw,wu,cw,z,zv,uz,zw⟩ := unpack w hw
  obtain ⟨vw',wu',cw',t,tv,ut,tw'⟩ := unpack w' hw'
  have zt := (fork hf uv vw vw' uz ut zw tw' wu wu' zv tv cw cw').resolve_left ne
  subst t
  have inc : insert u B ⊆ G.neighborFinset v ∩ G.neighborFinset z := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · simp [uv.symm,uz.symm]
    obtain ⟨va,au,ca,s,sv,us,sa⟩ := unpack a ha
    have za : G.Adj z a := by
      by_cases aw : a = w
      · simpa [aw] using zw
      have sz := (fork hf uv va vw us uz sa zw au wu sv zv ca cw).resolve_left aw
      simpa [sz] using sa
    simp [va,za]
  have un : u ∉ B := fun h => (unpack _ h).2.1 rfl
  have bound := (card_le_card inc).trans (hk _ zv uz)
  rw [card_insert_of_notMem un] at bound
  omega

theorem policy_path {V : Type*} {G : SimpleGraph V} (hf : (cycleGraph 6).Free G)
    (S T : V → V → Set V)
    (safes : ∀ {v u x}, x ∈ S v u → G.Adj u x ∧ x ≠ v ∧ ¬G.Adj v x)
    (safet : ∀ {v u x}, x ∈ T v u → G.Adj u x ∧ x ≠ v ∧ ¬G.Adj v x)
    (pols : ∀ {v u w x}, x ∈ S v u → x ∈ S v w → u = w)
    (polt : ∀ {v u w x}, x ∈ T v u → x ∈ T v w → u = w)
    {x y a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (xa : x ∈ S b a) (yb : y ∈ T a b)
    (xc : x ∈ S d c) (yd : y ∈ T c d) : a = c ∧ b = d := by
  obtain ⟨ax,xb,nbx⟩ := safes xa
  obtain ⟨by',ya,nay⟩ := safet yb
  obtain ⟨cx,xd,ndx⟩ := safes xc
  obtain ⟨dy,yc,ncy⟩ := safet yd
  by_cases ac : a = c
  · subst c
    exact ⟨rfl,polt yb yd⟩
  by_cases bd : b = d
  · subst d
    exact ⟨pols xa xc,rfl⟩
  exfalso
  apply no_six hf (x := x) (a := a) (b := b) (y := y) (c := d) (d := c)
    _ ax.symm ab by' dy.symm cd.symm cx
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true,not_false_eq_true]
  exact ⟨⟨ax.ne.symm,xb,(fun h => nay (h ▸ ax)),xd,cx.ne.symm⟩,
    ⟨ab.ne,ya.symm,(fun h => ndx (h ▸ ax)),ac⟩,
    ⟨by'.ne,bd,(fun h => nbx (h.symm ▸ cx))⟩,
    ⟨dy.ne.symm,yc⟩,cd.ne.symm⟩

theorem policy_capacity_on {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) {H : SimpleGraph V} (hsub : H ≤ G)
    (S T : V → V → Finset V)
    (safes : ∀ {v u x}, x ∈ S v u → G.Adj u x ∧ x ≠ v ∧ ¬G.Adj v x)
    (safet : ∀ {v u x}, x ∈ T v u → G.Adj u x ∧ x ≠ v ∧ ¬G.Adj v x)
    (pols : ∀ {v u w x}, x ∈ S v u → x ∈ S v w → u = w)
    (polt : ∀ {v u w x}, x ∈ T v u → x ∈ T v w → u = w)
    (E : Finset (V × V)) (cover : ∀ {a b x y}, H.Adj a b → x ∈ S b a → y ∈ T a b → (x,y) ∈ E) :
    ∑ d : H.Dart, (S d.snd d.fst).card * (T d.fst d.snd).card ≤ E.card := by
  classical
  let P := Sigma fun d : H.Dart => ↥(S d.snd d.fst) × ↥(T d.fst d.snd)
  let F (p : P) : E := ⟨(p.2.1.val,p.2.2.val),cover p.1.adj p.2.1.prop p.2.2.prop⟩
  have hinj : Function.Injective F := by
    rintro ⟨d,⟨x,y⟩⟩ ⟨q,⟨z,w⟩⟩ eq
    have ex : x.val=z.val := congrArg (fun a => a.val.1) eq
    have ey : y.val=w.val := congrArg (fun a => a.val.2) eq
    have memz : x.val ∈ S q.snd q.fst := ex ▸ z.prop
    have memw : y.val ∈ T q.fst q.snd := ey ▸ w.prop
    obtain ⟨h1,h2⟩ := policy_path hf (fun v u => (S v u : Set V)) (fun v u => (T v u : Set V))
      safes safet pols polt (hsub d.adj) (hsub q.adj) x.prop y.prop memz memw
    have de : d=q := by ext <;> assumption
    subst q
    obtain rfl : x=z := Subtype.ext ex
    obtain rfl : y=w := Subtype.ext ey
    rfl
  have hcard := Fintype.card_le_of_injective F hinj
  simpa only [P,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe] using hcard

theorem ordered_edge_quotas {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) (K : V → V → ℕ) (R : V → V → ℕ)
    (hk : ∀ u v z, z ≠ v → G.Adj u z → ((G.neighborFinset v) ∩ (G.neighborFinset z)).card ≤ K u v)
    (hr : ∀ v z, G.Adj z v → ((G.neighborFinset v) ∩ (G.neighborFinset z)).card ≤ R z v) :
    ∃ S T : V → V → Finset V,
      (∀ U ∈ [S,T], (∀ {u v w}, w ∈ U u v → G.Adj v w ∧ w ≠ u ∧ ¬G.Adj u w) ∧
        (∀ {u v v' w}, w ∈ U u v → w ∈ U u v' → v = v')) ∧
      ∀ u v, G.Adj u v →
        2 * G.degree v ≤ (S u v).card + (T u v).card + 2*(1+R u v) + max 2 (K u v - 1) := by
  classical
  let Q := fun u v => (G.neighborFinset v).filter (fun w => G.Adj u v ∧ w ≠ u ∧ ¬G.Adj u w)
  let S := fun u v => (Q u v).filter (fun w => ∀ z, G.Adj u z → G.Adj z w → v ≤ z)
  let T := fun u v => (Q u v).filter (fun w => ∀ z, G.Adj u z → G.Adj z w → z ≤ v)
  have uq {u v w : V} (h : w ∈ Q u v) : G.Adj v w ∧ G.Adj u v ∧ w ≠ u ∧ ¬G.Adj u w := by
    simpa only [Q,mem_filter,mem_neighborFinset] using h
  refine ⟨S,T,?_,?_⟩
  · intro U hU
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hU
    rcases hU with rfl | rfl
    · constructor
      · intro u v w h
        have a := uq (mem_filter.mp h).1
        exact ⟨a.1,a.2.2⟩
      · intro u v v' w h h'
        obtain ⟨hu,hh⟩ := mem_filter.mp h
        obtain ⟨hu',hh'⟩ := mem_filter.mp h'
        exact le_antisymm (hh _ (uq hu').2.1 (uq hu').1) (hh' _ (uq hu).2.1 (uq hu).1)
    · constructor
      · intro u v w h
        have a := uq (mem_filter.mp h).1
        exact ⟨a.1,a.2.2⟩
      · intro u v v' w h h'
        obtain ⟨hu,hh⟩ := mem_filter.mp h
        obtain ⟨hu',hh'⟩ := mem_filter.mp h'
        exact le_antisymm (hh' _ (uq hu).2.1 (uq hu).1) (hh _ (uq hu').2.1 (uq hu').1)
  intro u v uv
  let I := (G.neighborFinset v) ∩ (G.neighborFinset u)
  have base : G.degree v ≤ (Q u v).card + 1 + R u v := by
    have inc : G.neighborFinset v ⊆ insert u (Q u v ∪ I) := by
      intro w hw
      by_cases wu : w = u
      · exact mem_insert.mpr (Or.inl wu)
      apply mem_insert_of_mem
      by_cases a : G.Adj u w
      · exact mem_union_right _ (mem_inter.mpr ⟨hw,by simpa only [mem_neighborFinset] using a⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hw,uv,wu,a⟩)
    have c := (card_le_card inc).trans (card_insert_le _ _)
    have i : I.card ≤ R u v := hr v u uv
    rw [card_neighborFinset_eq_degree] at c
    have h := card_union_le (Q u v) I
    omega
  let L := Q u v \ S u v
  let M := Q u v \ T u v
  let A := (G.neighborFinset v).filter (fun w => w ≠ u ∧ ¬G.Adj u w ∧
    ∃ z, z ≠ v ∧ G.Adj u z ∧ G.Adj z w)
  have lower {w : V} (h : w ∈ L) : w ∈ Q u v ∧ ∃ z < v, G.Adj u z ∧ G.Adj z w := by
    obtain ⟨q,s⟩ := mem_sdiff.mp h
    refine ⟨q,?_⟩
    by_contra! bad
    exact s (mem_filter.mpr ⟨q,fun z uz zw => le_of_not_gt (fun zv => bad z zv uz zw)⟩)
  have upper {w : V} (h : w ∈ M) : w ∈ Q u v ∧ ∃ z > v, G.Adj u z ∧ G.Adj z w := by
    obtain ⟨q,s⟩ := mem_sdiff.mp h
    refine ⟨q,?_⟩
    by_contra! bad
    exact s (mem_filter.mpr ⟨q,fun z uz zw => le_of_not_gt (fun zv => bad z zv uz zw)⟩)
  have mk {w z : V} (q : w ∈ Q u v) (nz : z ≠ v) (uz : G.Adj u z) (zw : G.Adj z w) : w ∈ A :=
    mem_filter.mpr ⟨(mem_filter.mp q).1,(uq q).2.2.1,(uq q).2.2.2,z,nz,uz,zw⟩
  have sl : L ⊆ A := by
    intro w hw
    obtain ⟨q,z,lt,uz,zw⟩ := lower hw
    exact mk q lt.ne uz zw
  have sm : M ⊆ A := by
    intro w hw
    obtain ⟨q,z,lt,uz,zw⟩ := upper hw
    exact mk q lt.ne' uz zw
  have cost : L.card + M.card ≤ max 2 (K u v - 1) := by
    by_cases dis : Disjoint L M
    · rw [← card_union_of_disjoint dis]
      have hA : A.card ≤ max 1 (K u v - 1) := by
        unfold A
        convert! ambiguous_local hf uv (hk u v) using 3
      have ha := (card_le_card (Finset.union_subset sl sm)).trans hA
      omega
    obtain ⟨w,wl,wm⟩ := Finset.not_disjoint_iff.mp dis
    obtain ⟨q,z,zv,uz,zw⟩ := lower wl
    obtain ⟨_,t,tv,ut,tw⟩ := upper wm
    have sing : A ⊆ {w} := by
      intro y hy
      obtain ⟨vy,yu,ny,s,sv,us,sy⟩ := mem_filter.mp hy
      rw [mem_neighborFinset] at vy
      apply mem_singleton.mpr
      by_contra yn
      obtain ⟨vw,_,wu,nw⟩ := uq q
      have e1 := (fork hf uv vy vw us uz sy zw yu wu sv zv.ne ny nw).resolve_left yn
      have e2 := (fork hf uv vy vw us ut sy tw yu wu sv tv.ne' ny nw).resolve_left yn
      exact (zv.trans tv).ne (e1.symm.trans e2)
    have hl := card_le_card (sl.trans sing)
    have hm := card_le_card (sm.trans sing)
    simp only [card_singleton] at hl hm
    omega
  have ls := card_sdiff_add_card_eq_card (s := S u v) (t := Q u v) (filter_subset _ _)
  have ms := card_sdiff_add_card_eq_card (s := T u v) (t := Q u v) (filter_subset _ _)
  change L.card + _ = _ at ls
  change M.card + _ = _ at ms
  omega

theorem triangle_heavy_mass {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) {t : ℕ} (ht : 4 ≤ t) (x : V) :
    let N := G.neighborFinset x
    let Z := N.filter (fun a => t ≤ (N ∩ G.neighborFinset a).card)
    ∑ z ∈ Z, (N ∩ G.neighborFinset z).card ≤ G.degree x := by
  classical
  let N := G.neighborFinset x
  let W := fun a => N ∩ G.neighborFinset a
  let Z := N.filter (fun a => t ≤ (W a).card)
  change (∑ z ∈ Z, (W z).card) ≤ _
  have pair : (Z : Set V).PairwiseDisjoint W := by
    intro a ha b hb ab
    apply Finset.disjoint_left.mpr
    intro w wa wb
    have hx (z : V) (hz : z ∈ Z) : G.Adj x z ∧ t ≤ (W z).card := by
      simpa only [Z,N,mem_filter,mem_neighborFinset] using hz
    have unpack {z w : V} (h : w ∈ W z) : G.Adj x w ∧ G.Adj z w := by
      simpa only [W,N,mem_inter,mem_neighborFinset] using h
    obtain ⟨xa,ac⟩ := hx a ha
    obtain ⟨xb,bc⟩ := hx b hb
    obtain ⟨xw,aw⟩ := unpack wa
    have bw := (unpack wb).2
    have fresh (s : Finset V) (z : V) (hs : s.card ≤ 3) (hz : t ≤ (W z).card) :
        ∃ u ∈ W z, u ∉ s := exists_mem_notMem_of_card_lt_card (by omega)
    obtain ⟨u,hu,nu⟩ := fresh {w,b} a (by simpa using (card_insert_le w {b}).trans (by simp)) ac
    obtain ⟨y,hy,ny⟩ := fresh {w,a,u} b (by
      have h := card_insert_le w {a,u}
      have g := card_insert_le a {u}
      simp only [card_singleton] at g
      omega) bc
    simp only [mem_insert,mem_singleton,not_or] at nu ny
    obtain ⟨xu,au⟩ := unpack hu
    obtain ⟨xy,by'⟩ := unpack hy
    apply no_six hf (x := x) (a := u) (b := a) (y := w) (c := b) (d := y)
      _ xu au.symm aw bw.symm by' xy.symm
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true,not_false_eq_true]
    exact ⟨⟨xu.ne,xa.ne,xw.ne,xb.ne,xy.ne⟩,⟨au.ne.symm,nu.1,nu.2,(Ne.symm ny.2.2)⟩,
      ⟨aw.ne,ab,(Ne.symm ny.2.1)⟩,⟨bw.ne.symm,(Ne.symm ny.1)⟩,by'.ne⟩
  have cov : Z.biUnion W ⊆ N := by
    intro y hy
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp ha).1
  have sz := card_le_card cov
  rw [card_biUnion pair] at sz
  simpa only [N,card_neighborFinset_eq_degree] using sz

theorem local_triangle_sum {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) (v : V) :
    ∑ u ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset u).card ≤ 4*G.degree v := by
  classical
  let c := fun u => (G.neighborFinset v ∩ G.neighborFinset u).card
  have cap : (∑ z ∈ (G.neighborFinset v).filter (fun z => 4≤c z), c z) ≤ G.degree v :=
    triangle_heavy_mass hf (le_refl 4) v
  have point (u : V) : c u ≤ 3 + (if 4≤c u then c u else 0) := by split_ifs <;> omega
  have bound := sum_le_sum (s := G.neighborFinset v) (fun u _ => point u)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_neighborFinset_eq_degree,← sum_filter] at bound
  change (∑ u ∈ G.neighborFinset v, c u) ≤ _
  omega

theorem sum_darts_by_neighbors {V : Type*} [Fintype V] (H : SimpleGraph V) (f : V → V → ℝ) :
    ∑ d : H.Dart, f d.fst d.snd = ∑ v, ∑ u ∈ H.neighborFinset v, f v u := by
  classical
  let E : H.Dart ≃ (Σ v, ↥(H.neighborFinset v)) :=
    { toFun := fun d => ⟨d.fst,d.snd,by simpa only [mem_neighborFinset] using d.adj⟩
      invFun := fun ⟨v,u⟩ => ⟨(v,u),by simpa only [mem_neighborFinset] using u.prop⟩
      left_inv := by intro d; rfl
      right_inv := by rintro ⟨v,⟨u,h⟩⟩; rfl }
  calc
    _ = ∑ p : (Σ v, ↥(H.neighborFinset v)), f p.1 p.2 := E.sum_comp _
    _ = _ := by simp only [Fintype.sum_sigma,Finset.sum_coe_sort]

theorem triangle_charge {n : ℕ} {G : SimpleGraph (Fin n)} (hf : (cycleGraph 6).Free G) :
    ∑ d : G.Dart, (2+((G.neighborFinset d.fst ∩ G.neighborFinset d.snd).card:ℝ))/(G.degree d.fst:ℝ)
      ≤ 6*(n:ℝ) := by
  classical
  rw [sum_darts_by_neighbors G (fun v u => (2+((G.neighborFinset v ∩ G.neighborFinset u).card:ℝ))/(G.degree v:ℝ))]
  have row (v : Fin n) : (∑ u ∈ G.neighborFinset v,
      (2+((G.neighborFinset v ∩ G.neighborFinset u).card:ℝ))/(G.degree v:ℝ)) ≤ 6 := by
    rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree]
    by_cases z : G.degree v=0
    · simp [z]
    · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero z)).mpr
      have re : ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v ∩ G.neighborFinset u).card:ℝ) ≤
          4*(G.degree v:ℝ) := by exact_mod_cast local_triangle_sum hf v
      linarith
  have b := sum_le_sum (s := univ) (fun v _ => row v)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℝ) 6] using b

theorem arc_scale {x y z D : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hD : 0 ≤ D) :
    3*D^2*z ≤ (x*y)*z^3+D^3/x+D^3/y := by
  have h := mul_le_mul_of_nonneg_right (UpperDegree.cubic_edge_lower (mul_pos hx hz)
    (mul_pos hy hz) hD) hz.le
  field_simp at h ⊢
  nlinarith only [h]

theorem weighted_nonneg {n : ℕ} {H : SimpleGraph (Fin n)} (r : H.Dart → ℝ)
    (hr : ∀ v, 0 ≤ r v) {s : ℝ} (hs : 0<s)
    (cap : ∑ d : H.Dart, ((H.degree d.fst : ℝ)*r d^3)*((H.degree d.snd : ℝ)*r d.symm^3)
      ≤ (n : ℝ)^2*s^3) :
    ∑ d : H.Dart, r d*r d.symm ≤ s*(n:ℝ)^(4/3 : ℝ) := by
  classical
  by_cases z : n=0
  · subst n
    haveI : IsEmpty H.Dart := ⟨fun d => Fin.elim0 d.fst⟩
    simp [Real.zero_rpow (by norm_num : (4/3:ℝ)≠0)]
  let D := s*(n:ℝ)^(1/3 : ℝ)
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  have dp : 0 < D := mul_pos hs (Real.rpow_pos_of_pos np _)
  have cube : D^3 = (n:ℝ)*s^3 := by
    unfold D
    rw [mul_pow,← Real.rpow_mul_natCast np.le]
    norm_num
    ring
  have vpow : s*(n:ℝ)^(4/3 : ℝ) = (n:ℝ)*D := by
    rw [show (4/3:ℝ)=1+1/3 by norm_num,Real.rpow_add np,Real.rpow_one]
    dsimp only [D]; ring
  have deg {u v} (uv : H.Adj u v) : (0:ℝ)<H.degree u := by
    exact_mod_cast (H.degree_pos_iff_exists_adj u).mpr ⟨v,uv⟩
  have row (d : H.Dart) :
      (3*D^2)*(r d*r d.symm) ≤
      ((H.degree d.fst:ℝ)*r d^3)*((H.degree d.snd:ℝ)*r d.symm^3) +
      D^3*((1:ℝ)/H.degree d.fst) + D^3*((1:ℝ)/H.degree d.snd) := by
    by_cases z : r d * r d.symm = 0
    · rw [z,mul_zero]
      have r1 := hr d
      have r2 := hr d.symm
      positivity
    have zp := lt_of_le_of_ne (mul_nonneg (hr d) (hr d.symm)) (Ne.symm z)
    have h := arc_scale (deg d.adj) (deg d.adj.symm) zp dp.le
    convert h using 1 <;> ring
  have sum := sum_le_sum (s := univ) (fun d _ => row d)
  simp only [sum_add_distrib,← mul_sum] at sum
  have one := UpperDegree.inverse_sum H
  rw [Fintype.card_fin] at one
  have two : (∑ d : H.Dart, (1:ℝ)/H.degree d.snd) ≤ n := by
    convert one using 1
    exact Equiv.sum_comp ((Dart.symm_involutive (G := H)).toPerm _)
      (fun d : H.Dart => (1:ℝ)/H.degree d.fst)
  rw [vpow]
  by_contra! bad
  have big := mul_lt_mul_of_pos_left bad (show 0 < 3*D^2 by positivity)
  have iden : 3*D^2*((n:ℝ)*D) = 3*(n:ℝ)^2*s^3 := by
    calc
      _ = 3*n*D^3 := by ring
      _ = _ := by rw [cube]; ring
  rw [iden] at big
  rw [cube] at sum
  nlinarith only [sum,big,cap,mul_le_mul_of_nonneg_left one (mul_nonneg np.le (pow_nonneg hs.le 3)),
    mul_le_mul_of_nonneg_left two (mul_nonneg np.le (pow_nonneg hs.le 3))]

theorem chord_cube {g f : ℝ} (hg : 0 ≤ g) (hg' : g < 1) (h : (1-g)^3 ≤ 1/2)
    (hf : 0≤f) (hf' : f≤1) : (1-g*f)^3 ≤ 1-f/2 := by
  have fac : 0 ≤ 3-g*(1+f) := by
    nlinarith only [mul_le_mul_of_nonneg_right hg'.le (by linarith : 0≤1+f),hf']
  have prod : 0 ≤ (f*(1-f)*g^2)*(3-g*(1+f)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hf (sub_nonneg.mpr hf')) (sq_nonneg g)) fac
  nlinarith only [prod,mul_le_mul_of_nonneg_left h hf]

theorem cell_loss {g f l d A : ℝ} (hg : 0≤g) (hg' : g<1) (gc : (1-g)^3 ≤ 1/2)
    (hf : 0≤f) (hf' : f≤1) (hl : 0≤l) (hd : 0≤d) (hA : 0≤A)
    (q : 2*d ≤ A+2*d*l+d*f) :
    2*d*(max 0 (1-g*f-2*l))^3 ≤ A := by
  by_cases zero : 1-g*f-2*l ≤ 0
  · simp [max_eq_left zero,hA]
  have pos := lt_of_not_ge zero
  have gf := mul_nonneg hg hf
  have w : 0 ≤ 1-2*l := by linarith
  have wle : 1-2*l ≤ 1 := by linarith
  have p : 0 ≤ 1-g*f := by linarith
  have le : 1-g*f-2*l ≤ (1-g*f)*(1-2*l) := by nlinarith only [mul_nonneg gf hl]
  have pow := pow_le_pow_left₀ pos.le le 3
  rw [mul_pow] at pow
  have ch := chord_cube hg hg' gc hf hf'
  have wc : (1-2*l)^3 ≤ 1-2*l := by simpa using pow_le_pow_of_le_one w wle (by decide : 1≤3)
  have comp := mul_le_mul ch wc (pow_nonneg w 3) (by linarith : 0≤1-f/2)
  have bound := pow.trans comp
  rw [max_eq_right pos.le]
  have prod := mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*d by positivity)
  nlinarith only [q,prod,mul_nonneg (mul_nonneg hd hl) (sub_nonneg.mpr hf')]

theorem row_change {h d m M : ℝ} (hz : 0<h) (hd : h≤d) (hm : m≤h^2) (hM : m≤M) :
    m/h ≤ M/d + (d-h) := by
  have dp := hz.trans_le hd
  apply (div_le_iff₀ hz).mpr
  rw [add_mul,div_mul_eq_mul_div,div_add' _ _ _ dp.ne']
  apply (le_div_iff₀ dp).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hm),
    mul_nonneg hz.le (sq_nonneg (d-h)),mul_le_mul_of_nonneg_right hM hz.le]

theorem local_charge_transfer {V : Type*} [Fintype V] {H G : SimpleGraph V}
    (sub : H ≤ G) (K : V → V → ℕ) :
    (∑ d : H.Dart, (min (K d.snd d.fst) (H.degree d.fst):ℕ)/(H.degree d.fst:ℝ)) ≤
      (∑ v, (∑ u ∈ G.neighborFinset v, (K u v:ℝ))/(G.degree v:ℝ)) +
      (2*(G.edgeFinset.card:ℝ)-2*(H.edgeFinset.card:ℝ)) := by
  classical
  have inc (v : V) : H.neighborFinset v ⊆ G.neighborFinset v := by
    intro u hu
    simp only [mem_neighborFinset] at hu ⊢
    exact sub hu
  have row (v : V) :
      (∑ u ∈ H.neighborFinset v, (min (K u v) (H.degree v):ℕ)/(H.degree v:ℝ)) ≤
      (∑ u ∈ G.neighborFinset v, (K u v:ℝ))/(G.degree v:ℝ) + ((G.degree v:ℝ) - (H.degree v:ℝ)) := by
    have deg : H.degree v ≤ G.degree v := by
      simpa only [card_neighborFinset_eq_degree] using card_le_card (inc v)
    by_cases z : H.degree v=0
    · simp only [z,Nat.cast_zero,div_zero,sum_const_zero,sub_zero]
      positivity
    rw [← sum_div]
    apply row_change (by exact_mod_cast Nat.pos_of_ne_zero z) (by exact_mod_cast deg)
    · have h := sum_le_sum (s := H.neighborFinset v) (fun u _ =>
        (show ((min (K u v) (H.degree v):ℕ):ℝ) ≤ H.degree v by exact_mod_cast min_le_right _ _))
      simpa only [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,sq] using h
    · apply le_trans (sum_le_sum (fun u _ =>
        (show ((min (K u v) (H.degree v):ℕ):ℝ) ≤ K u v by exact_mod_cast min_le_left _ _)))
      apply sum_le_sum_of_subset_of_nonneg (inc v)
      intros; positivity
  have sm := sum_le_sum (s := univ) (fun v _ => row v)
  rw [sum_add_distrib,sum_sub_distrib] at sm
  have sumdeg (J : SimpleGraph V) : (∑ v, (J.degree v:ℝ)) = 2*(J.edgeFinset.card:ℝ) := by
    exact_mod_cast J.sum_degrees_eq_twice_card_edges
  rw [sumdeg,sumdeg] at sm
  exact le_trans (sum_darts_by_neighbors H (fun v u => (min (K u v) (H.degree v):ℕ)/(H.degree v:ℝ))).le sm

theorem direct_policy_bound {n : ℕ} {J : SimpleGraph (Fin n)} (hf : (cycleGraph 6).Free J)
    (K : Fin n → Fin n → ℕ) (hk : ∀ u v z, z ≠ v → J.Adj u z → (J.neighborFinset v ∩ J.neighborFinset z).card ≤ K u v)
    (E : Finset (Fin n × Fin n))
    (cover : ∀ {x u v y}, J.Adj x u → J.Adj u v → J.Adj v y →
      x≠v → y≠u → x≠y → (x,y)∈E)
    {s : ℝ} (hs : 0<s) (size : (E.card:ℝ) ≤ (n:ℝ)^2*s^3) 
    {g : ℝ} (hg : 0≤g) (hg' : g<1) (gc : (1-g)^3 ≤ 1/2) :
    2*(J.edgeFinset.card:ℝ) ≤ s*(n:ℝ)^(4/3 : ℝ) +
      2*g*(∑ v, (∑ u ∈ J.neighborFinset v, (K u v:ℝ))/(J.degree v:ℝ)) + 24*n := by
  classical
  let W := fun u v => min (K u v) (J.degree v)
  have kw : ∀ u v z, z ≠ v → J.Adj u z → (J.neighborFinset v ∩ J.neighborFinset z).card ≤ W u v := by
    intro u v z h uz
    apply le_min (hk u v z h uz)
    simpa only [card_neighborFinset_eq_degree] using card_le_card
      (inter_subset_left (s₁ := J.neighborFinset v) (s₂ := J.neighborFinset z))
  let R := fun u v => (J.neighborFinset v ∩ J.neighborFinset u).card
  obtain ⟨S,T,pol,q⟩ := ordered_edge_quotas hf W R kw (fun _ _ _ => le_rfl)
  let f (u v : Fin n) : ℝ := (min (K u v) (J.degree v):ℕ)/(J.degree v:ℝ)
  let l (u v : Fin n) : ℝ := (2 + (R u v:ℝ))/(J.degree v:ℝ)
  let r (u v : Fin n) := max 0 (1-g*f u v-2*l u v)
  have rp (u v) : 0 ≤ r u v := le_max_left _ _
  have quota {v u : Fin n} (vu : J.Adj v u) :
      2*((J.degree u:ℝ)*(r v u)^3) ≤ (S v u).card + ((T v u).card:ℝ) := by
    have h2 := q v u vu
    dsimp only [W] at h2
    have nat : 2*J.degree u ≤ (S v u).card + (T v u).card +
      2*(2+R v u) + min (K v u) (J.degree u) := by omega
    have realq : 2*(J.degree u:ℝ) ≤ (S v u).card + ((T v u).card:ℝ) +
      2*(2+(R v u:ℝ)) + (min (K v u) (J.degree u):ℕ) := by exact_mod_cast nat
    have dp : (0:ℝ) < J.degree u := by
      exact_mod_cast (J.degree_pos_iff_exists_adj u).mpr ⟨v,vu.symm⟩
    have fpos : 0≤f v u := by unfold f; positivity
    have fle : f v u≤1 := by
      unfold f
      exact (div_le_one dp).mpr (by exact_mod_cast min_le_right (K v u) (J.degree u))
    have lp : 0≤l v u := by unfold l; positivity
    have idf : (J.degree u:ℝ)*f v u = (min (K v u) (J.degree u):ℕ) := mul_div_cancel₀ _ dp.ne'
    have idl : (J.degree u:ℝ)*l v u = 2+(R v u:ℝ) := mul_div_cancel₀ _ dp.ne'
    have cell := cell_loss hg hg' gc fpos fle lp dp.le
      (by positivity : 0 ≤ ((S v u).card:ℝ)+(T v u).card) (by linarith only [realq,idf,idl])
    change 2*((J.degree u:ℝ) * (max 0 (1-g*f v u-2*l v u))^3) ≤ _
    linarith only [cell]
  have bound (U : Fin n → Fin n → Finset (Fin n)) (hU : U ∈ [S,T])
      (W : Fin n → Fin n → Finset (Fin n)) (hW : W ∈ [S,T]) :
      (∑ d : J.Dart, ((U d.snd d.fst).card:ℝ)*(W d.fst d.snd).card) ≤ (n:ℝ)^2*s^3 := by
    have base := policy_capacity_on hf (le_refl J) U W (pol U hU).1 (pol W hW).1 (pol U hU).2
      (pol W hW).2 E (by
        intro a b x y ab hx hy
        obtain ⟨ax,xb,bx⟩ := (pol U hU).1 hx
        obtain ⟨by',ya,ay⟩ := (pol W hW).1 hy
        exact cover ax.symm ab by' xb ya (fun e => ay (e ▸ ax)))
    apply le_trans _ size
    exact_mod_cast base
  have cs := bound S (by simp) S (by simp)
  have ct := bound S (by simp) T (by simp)
  have tc := bound T (by simp) S (by simp)
  have tt := bound T (by simp) T (by simp)
  let X (u v : Fin n) := (J.degree v:ℝ)*(r u v)^3
  have row (d : J.Dart) : 4*(X d.snd d.fst*X d.fst d.snd) ≤
      ((S d.snd d.fst).card:ℝ)*(S d.fst d.snd).card +
      ((S d.snd d.fst).card:ℝ)*(T d.fst d.snd).card +
      ((T d.snd d.fst).card:ℝ)*(S d.fst d.snd).card +
      ((T d.snd d.fst).card:ℝ)*(T d.fst d.snd).card := by
    have xpos (u v) : 0 ≤ X u v := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (rp u v) 3)
    have h := mul_le_mul (quota d.adj.symm) (quota d.adj) (mul_nonneg (by norm_num) (xpos _ _)) (by positivity)
    change 2*X d.snd d.fst*(2*X d.fst d.snd) ≤ _ at h
    linarith only [h]
  have sm := sum_le_sum (s := univ) (fun d _ => row d)
  simp only [← mul_sum,sum_add_distrib] at sm
  have boundX : ∑ d : J.Dart, X d.snd d.fst*X d.fst d.snd ≤ (n:ℝ)^2*s^3 := by linarith only [sm,cs,ct,tc,tt]
  have upper := weighted_nonneg (fun d : J.Dart => r d.snd d.fst) (fun d => rp d.snd d.fst) hs boundX
  have base (d : J.Dart) :
      1-g*f d.snd d.fst-2*l d.snd d.fst-g*f d.fst d.snd-2*l d.fst d.snd ≤
      r d.snd d.fst*r d.fst d.snd := by
    have left : 1-g*f d.snd d.fst-2*l d.snd d.fst ≤ r d.snd d.fst := le_max_right _ _
    have right : 1-g*f d.fst d.snd-2*l d.fst d.snd ≤ r d.fst d.snd := le_max_right _ _
    have small (u v) : r u v ≤ 1 := by
      unfold r
      apply max_le (by norm_num)
      have fp : 0≤f u v := by unfold f; positivity
      have lp : 0≤l u v := by unfold l; positivity
      linarith only [mul_nonneg hg fp,lp]
    nlinarith only [left,right,mul_nonneg (sub_nonneg.mpr (small d.snd d.fst)) (sub_nonneg.mpr (small d.fst d.snd))]
  have lower := (sum_le_sum (s := univ) (fun d _ => base d)).trans upper
  simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one,J.dart_card_eq_twice_card_edges,
    Nat.cast_mul,Nat.cast_ofNat] at lower
  have swap (w : Fin n → Fin n → ℝ) : (∑ d : J.Dart, w d.fst d.snd) = ∑ d : J.Dart, w d.snd d.fst :=
    Equiv.sum_comp ((Dart.symm_involutive (G := J)).toPerm _) (fun d : J.Dart => w d.snd d.fst)
  rw [swap f,swap l] at lower
  have aux := local_charge_transfer (le_refl J) K
  simp only [sub_self,add_zero] at aux
  have fs : (∑ d : J.Dart, f d.snd d.fst) ≤ _ := aux
  have ls : (∑ d : J.Dart, l d.snd d.fst) ≤ 6*n := triangle_charge hf
  linarith only [lower,mul_le_mul_of_nonneg_left fs hg,ls]

theorem choose_book_charges {n : ℕ} (G : SimpleGraph (Fin n)) (h : Fin n → ℕ) :
    let c := fun v z => (G.neighborFinset v ∩ G.neighborFinset z).card
    let Z := fun v => univ.filter (fun z => z ≠ v ∧ h v < c v z)
    ∃ K : Fin n → Fin n → ℕ,
      (∀ u v z, z ≠ v → G.Adj u z → c v z ≤ K u v) ∧
      (∑ v, (∑ u ∈ G.neighborFinset v, (K u v:ℝ))/(G.degree v:ℝ)) ≤
      (∑ v, (h v:ℝ)) + ∑ v, (∑ z ∈ Z v, (c v z:ℝ)*((c v z-h v:ℕ):ℝ))/(G.degree v:ℝ) := by
  classical
  dsimp only
  let c := fun v z => (G.neighborFinset v ∩ G.neighborFinset z).card
  let Z := fun v => univ.filter (fun z => z ≠ v ∧ h v < c v z)
  let K := fun u v => h v + ∑ z ∈ Z v, if G.Adj z u then c v z-h v else 0
  refine ⟨K,?_,?_⟩
  · intro u v z zv uz
    by_cases zl : c v z ≤ h v
    · exact zl.trans (Nat.le_add_right _ _)
    have hz : z ∈ Z v := mem_filter.mpr ⟨mem_univ _,zv,lt_of_not_ge zl⟩
    have a := single_le_sum (s := Z v) (f := fun w => if G.Adj w u then c v w-h v else 0)
      (fun _ _ => Nat.zero_le _) hz
    simp only [uz.symm,if_true] at a
    change c v z ≤ h v + _
    omega
  have count (v z : Fin n) : ∑ u ∈ G.neighborFinset v, (if G.Adj z u then c v z-h v else 0) = c v z*(c v z-h v) := by
    have eq : (G.neighborFinset v).filter (fun u => G.Adj z u) =
        G.neighborFinset v ∩ G.neighborFinset z := by
      ext u
      simp only [mem_filter,mem_inter,mem_neighborFinset]
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul,Nat.cast_id]
  have row (v : Fin n) : (∑ u ∈ G.neighborFinset v, (K u v:ℝ))/(G.degree v:ℝ) ≤
      h v + (∑ z ∈ Z v, (c v z:ℝ)*((c v z-h v:ℕ):ℝ))/(G.degree v:ℝ) := by
    have nat : ∑ u ∈ G.neighborFinset v, K u v = G.degree v*h v + ∑ z ∈ Z v, c v z*(c v z-h v) := by
      dsimp only [K]
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_neighborFinset_eq_degree,sum_comm]
      simp only [count]
    have re : ∑ u ∈ G.neighborFinset v, (K u v:ℝ) = (G.degree v:ℝ)*h v + ∑ z ∈ Z v, (c v z:ℝ)*((c v z-h v:ℕ):ℝ) := by
      exact_mod_cast nat
    rw [re,add_div]
    by_cases zero : G.degree v=0
    · simp [zero]
    · have p : (G.degree v:ℝ) ≠ 0 := by exact_mod_cast zero
      simp [p]
  have s := sum_le_sum (s := univ) (fun v _ => row v)
  simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using s

theorem codegree_tail_bound {n : ℕ} {G : SimpleGraph (Fin n)} (hf : (cycleGraph 6).Free G)
    (E : Finset (Fin n × Fin n))
    (cover : ∀ {x u v y}, G.Adj x u → G.Adj u v → G.Adj v y →
      x≠v → y≠u → x≠y → (x,y)∈E)
    {s : ℝ} (hs : 0<s) (size : (E.card:ℝ) ≤ (n:ℝ)^2*s^3) (h : Fin n → ℕ) :
    let c := fun v z => (G.neighborFinset v ∩ G.neighborFinset z).card
    let Z := fun v => univ.filter (fun z => z ≠ v ∧ h v < c v z)
    let M := (∑ v, (h v:ℝ)) + ∑ v, (∑ z ∈ Z v, (c v z:ℝ)*((c v z-h v:ℕ):ℝ))/(G.degree v:ℝ)
    let g := 1-(1/2:ℝ)^(1/3:ℝ)
    (G.edgeFinset.card:ℝ) ≤ s/2*(n:ℝ)^(4/3:ℝ) + g*M + 12*n := by
  classical
  dsimp only
  let z := (1/2:ℝ)^(1/3:ℝ)
  have zp : 0<z := Real.rpow_pos_of_pos (by norm_num) _
  have zl : z<1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have iden : z^3=(1/2:ℝ) := by
    unfold z
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  obtain ⟨K,hk,kw⟩ := choose_book_charges G h
  have bound := direct_policy_bound hf K hk E cover hs size (g := 1-z)
    (sub_nonneg.mpr zl.le) (by linarith) (by simpa only [sub_sub_cancel] using iden.le)
  change _ ≤ _ + (1-z)*_ + _
  linarith only [bound,mul_le_mul_of_nonneg_left kw (sub_nonneg.mpr zl.le)]

open Filter in
theorem squared_mass_eventually {a b : ℝ} (ha : 0 < a)
    (hb : 2*(1-(1/2:ℝ)^(1/3:ℝ))*b < 2*a-1) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (cycleGraph 6).Free G →
      a*(n : ℝ)^(4/3 : ℝ) < G.edgeFinset.card → ∀ h : Fin n → ℕ,
      let c := fun v z => (G.neighborFinset v ∩ G.neighborFinset z).card
      let Z := fun v => univ.filter (fun z => z ≠ v ∧ h v < c v z)
      b*(n:ℝ)^(4/3:ℝ) < (∑ v, (h v:ℝ)) +
        ∑ v, (∑ z ∈ Z v, (c v z:ℝ)*((c v z-h v:ℕ):ℝ))/(G.degree v:ℝ) := by
  classical
  let g := 1-(1/2:ℝ)^(1/3:ℝ)
  have gp : 0<g := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
  have gl : g<1 := by
    unfold g
    linarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/2) (1/3:ℝ)]
  change 2*g*b < 2*a-1 at hb
  let gap := 2*a-1-2*g*b
  have pos : 0 < gap := by dsimp [gap]; linarith
  have tow : Tendsto (fun n : ℕ => (n:ℝ)^(1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [tow.eventually_gt_atTop (24/gap),
    eventually_ge_atTop (1:ℕ)] with n hn hn1
  intro G hf he h
  dsimp only
  let c := fun v z => (G.neighborFinset v ∩ G.neighborFinset z).card
  let Z := fun v => univ.filter (fun z => z ≠ v ∧ h v < c v z)
  let M := (∑ v, (h v:ℝ)) + ∑ v, (∑ z ∈ Z v, (c v z:ℝ)*((c v z-h v:ℕ):ℝ))/(G.degree v:ℝ)
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hpow : 0 < (n:ℝ)^(4/3 : ℝ) := Real.rpow_pos_of_pos np _
  have eq : (n : ℝ)^(4/3 : ℝ) = n*(n : ℝ)^(1/3 : ℝ) := by
    rw [show (4/3:ℝ) = 1+1/3 by norm_num,Real.rpow_add np,Real.rpow_one]
  have rad : 24*(n:ℝ) < gap*((n:ℝ)^(4/3 : ℝ)) := by
    rw [eq]
    have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ pos).mp hn) np
    linarith only [h]
  have bound := codegree_tail_bound hf (univ : Finset (Fin n × Fin n))
    (fun _ _ _ _ _ _ => mem_univ _) (s := 1) (by norm_num) (by
      simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,one_pow,mul_one,sq]
      exact le_rfl) h
  change (G.edgeFinset.card:ℝ) ≤ (1/2:ℝ)*(n:ℝ)^(4/3:ℝ)+g*M+12*n at bound
  change b*(n:ℝ)^(4/3:ℝ) < M
  by_contra! bad
  have fail := mul_le_mul_of_nonneg_left bad gp.le
  dsimp only [gap] at rad
  linarith only [bound,he,rad,fail]

theorem opposite_light {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) {v z a b : V} (vz : v ≠ z) (ab : a ≠ b)
    (va : G.Adj v a) (za : G.Adj z a) (vb : G.Adj v b) (zb : G.Adj z b)
    (heavy : 4 ≤ (G.neighborFinset v ∩ G.neighborFinset z).card) :
    (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 2 := by
  classical
  by_contra! large
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({v,z}:Finset V)) (t := G.neighborFinset a ∩ G.neighborFinset b) (by
      have h := card_insert_le v {z}; simp only [card_singleton] at h; omega)
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({a,b,y}:Finset V)) (t := G.neighborFinset v ∩ G.neighborFinset z) (by
      have h := card_insert_le a {b,y}; have k := card_insert_le b {y}
      simp only [card_singleton] at k; omega)
  simp only [mem_insert,mem_singleton,not_or] at ny nw
  simp only [mem_inter,mem_neighborFinset] at hy hw
  apply no_six hf (x := v) (a := a) (b := y) (y := b) (c := z) (d := w)
    _ va hy.1 hy.2.symm zb.symm hw.2 hw.1.symm
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true,not_false_eq_true]
  exact ⟨⟨va.ne,Ne.symm ny.1,vb.ne,vz,hw.1.ne⟩,⟨hy.1.ne,ab,za.ne.symm,Ne.symm nw.1⟩,
    ⟨hy.2.ne.symm,ny.2,Ne.symm nw.2.2⟩,⟨zb.ne.symm,Ne.symm nw.2.1⟩,hw.2.ne⟩

theorem labelled_bound_of_injection {V W P : Type*} [Fintype V] [Fintype W] [Fintype P]
    (G : SimpleGraph V) (H : SimpleGraph W) (F : P → Copy H G) (inj : Function.Injective F) :
    Fintype.card P ≤ G.labelledCopyCount H := by
  classical
  unfold labelledCopyCount
  exact Fintype.card_le_of_injective F inj

theorem wide_squares {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) :
    let c := fun v z => (G.neighborFinset v ∩ G.neighborFinset z).card
    2*(∑ v, ∑ z ∈ univ.filter (fun z => z ≠ v ∧ 4≤c v z), c v z*(c v z-1)) ≤
      G.labelledCopyCount (cycleGraph 4) := by
  classical
  let W := fun v z => G.neighborFinset v ∩ G.neighborFinset z
  let Z := fun v => univ.filter (fun z => z ≠ v ∧ 4≤(W v z).card)
  let P := Σ v, Σ z : Z v, ↥((W v z.val).offDiag)
  let v (p : P) := p.1
  let z (p : P) := p.2.1.val
  let a (p : P) := p.2.2.val.1
  let b (p : P) := p.2.2.val.2
  have unpack (p : P) : v p ≠ z p ∧ a p ≠ b p ∧ G.Adj (v p) (a p) ∧ G.Adj (z p) (a p) ∧
      G.Adj (v p) (b p) ∧ G.Adj (z p) (b p) ∧ 4 ≤ (W (v p) (z p)).card := by
    obtain ⟨_,ne,large⟩ := mem_filter.mp p.2.1.prop
    obtain ⟨ha,hb,ab⟩ := mem_offDiag.mp p.2.2.prop
    simp only [W,mem_inter,mem_neighborFinset] at ha hb
    exact ⟨ne.symm,ab,ha.1,ha.2,hb.1,hb.2,large⟩
  have make {v a z b : V} (vz : v ≠ z) (ab : a ≠ b)
      (va : G.Adj v a) (za : G.Adj z a) (vb : G.Adj v b) (zb : G.Adj z b) :
      ∃ f : Copy (cycleGraph 4) G, f 0=v ∧ f 1=a ∧ f 2=z ∧ f 3=b := by
    have hn : [v,a,z,b].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        List.nodup_nil,and_true,not_false_eq_true]
      exact ⟨⟨va.ne,vz,vb.ne⟩,⟨za.ne.symm,ab⟩,zb.ne⟩
    refine ⟨⟨⟨[v,a,z,b].get,?_⟩,hn.injective_get⟩,rfl,rfl,rfl,rfl⟩
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first | exact va | exact za | exact vb | exact zb | exact va.symm | exact za.symm |
              exact vb.symm | exact zb.symm | exact absurd h (by decide)
  have mf (p : P) : ∃ f : Copy (cycleGraph 4) G, f 0=v p ∧ f 1=a p ∧ f 2=z p ∧ f 3=b p := by
    obtain ⟨vz,ab,va,za,vb,zb,_⟩ := unpack p
    exact make vz ab va za vb zb
  have mr (p : P) : ∃ f : Copy (cycleGraph 4) G, f 0=a p ∧ f 1=z p ∧ f 2=b p ∧ f 3=v p := by
    obtain ⟨vz,ab,va,za,vb,zb,_⟩ := unpack p
    exact make ab vz.symm za.symm zb.symm va.symm vb.symm
  choose f hf0 hf1 hf2 hf3 using mf
  choose g hg0 hg1 hg2 hg3 using mr
  have extp {p q : P} (ev : v p=v q) (ez : z p=z q) (ea : a p=a q) (eb : b p=b q) : p=q := by
    obtain ⟨v,⟨⟨z,hz⟩,⟨⟨a,b⟩,hm⟩⟩⟩ := p
    obtain ⟨v',⟨⟨z',hz'⟩,⟨⟨a',b'⟩,hm'⟩⟩⟩ := q
    change v=v' at ev; change z=z' at ez; change a=a' at ea; change b=b' at eb
    subst v'; subst z'; subst a'; subst b'; rfl
  have injf : Function.Injective f := by
    intro p q h
    exact extp
      ((hf0 p).symm.trans ((congrArg (fun F : Copy (cycleGraph 4) G => F 0) h).trans (hf0 q)))
      ((hf2 p).symm.trans ((congrArg (fun F : Copy (cycleGraph 4) G => F 2) h).trans (hf2 q)))
      ((hf1 p).symm.trans ((congrArg (fun F : Copy (cycleGraph 4) G => F 1) h).trans (hf1 q)))
      ((hf3 p).symm.trans ((congrArg (fun F : Copy (cycleGraph 4) G => F 3) h).trans (hf3 q)))
  have injg : Function.Injective g := by
    intro p q h
    exact extp
      ((hg3 p).symm.trans ((congrArg (fun F : Copy (cycleGraph 4) G => F 3) h).trans (hg3 q)))
      ((hg1 p).symm.trans ((congrArg (fun F : Copy (cycleGraph 4) G => F 1) h).trans (hg1 q)))
      ((hg0 p).symm.trans ((congrArg (fun F : Copy (cycleGraph 4) G => F 0) h).trans (hg0 q)))
      ((hg2 p).symm.trans ((congrArg (fun F : Copy (cycleGraph 4) G => F 2) h).trans (hg2 q)))
  have dis (p q : P) : f p ≠ g q := by
    intro eq
    have ev : v p=a q := (hf0 p).symm.trans (eq ▸ hg0 q)
    have ez : z p=b q := (hf2 p).symm.trans (eq ▸ hg2 q)
    obtain ⟨vz,ab,va,za,vb,zb,large⟩ := unpack q
    have small := opposite_light hf vz ab va za vb zb large
    have large' := (unpack p).2.2.2.2.2.2
    rw [ev,ez] at large'
    change 4 ≤ (G.neighborFinset (a q) ∩ G.neighborFinset (b q)).card at large'
    omega
  let F : P ⊕ P → Copy (cycleGraph 4) G := Sum.elim f g
  have inject : Function.Injective F := by
    intro p q he
    cases p <;> cases q
    · exact congrArg Sum.inl (injf he)
    · exact False.elim (dis _ _ he)
    · exact False.elim (dis _ _ he.symm)
    · exact congrArg Sum.inr (injg he)
  have bound := labelled_bound_of_injection G (cycleGraph 4) F inject
  have cp : Fintype.card P = ∑ x, ∑ y ∈ Z x, (W x y).card*((W x y).card-1) := by
    simp only [P,Fintype.card_sigma,Fintype.card_coe,offDiag_card,
      Nat.mul_sub_left_distrib,mul_one]
    apply sum_congr rfl
    intro x _
    exact sum_coe_sort (Z x) (fun z => (W x z).card*(W x z).card-(W x z).card)
  rw [Fintype.card_sum,cp,← two_mul] at bound
  exact bound

theorem four_cycle_width {n : ℕ} {G : SimpleGraph (Fin n)}
    (hf : (cycleGraph 6).Free G) :
    ∃ h : Fin n → ℕ,
      (∀ v z, z ≠ v → (G.neighborFinset v ∩ G.neighborFinset z).card ≤ h v) ∧
      (∑ v, (h v:ℝ)) ≤ 3*n + Real.sqrt ((n:ℝ)*G.labelledCopyCount (cycleGraph 4)/2) := by
  classical
  let c := fun v z => (G.neighborFinset v ∩ G.neighborFinset z).card
  let Z := fun v => univ.filter (fun z => z≠v ∧ 4≤c v z)
  let R := fun v => ∑ z ∈ Z v, c v z*(c v z-1)
  refine ⟨fun v => 3+(R v).sqrt,?_,?_⟩
  · intro v z zv
    by_cases big : 4 ≤ c v z
    · have h := single_le_sum (s := Z v) (f := fun z => c v z*(c v z-1))
        (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,zv,big⟩)
      have sq : c v z-1 ≤ (R v).sqrt := Nat.le_sqrt.mpr
        ((Nat.mul_le_mul_right _ (Nat.sub_le (c v z) 1)).trans h)
      change c v z ≤ 3+(R v).sqrt
      omega
    · change c v z ≤ 3+(R v).sqrt
      omega
  · have wide : 2*(∑ v, R v) ≤ G.labelledCopyCount (cycleGraph 4) := wide_squares hf
    have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℕ) (r := fun v => (R v).sqrt)
      (f := fun _ => (1:ℕ)) (g := R) univ (by simp) (by simp)
      (fun v _ => by simpa only [one_mul] using Nat.sqrt_le' (R v))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at cs
    have both : 2*(∑ v, (R v).sqrt)^2 ≤ n*G.labelledCopyCount (cycleGraph 4) := calc
      _ ≤ 2*(n*∑ v, R v) := Nat.mul_le_mul_left 2 cs
      _ = n*(2*∑ v, R v) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ wide
    have re : 2*(∑ v, ((R v).sqrt:ℝ))^2 ≤ (n:ℝ)*G.labelledCopyCount (cycleGraph 4) := by exact_mod_cast both
    have root : (∑ v, ((R v).sqrt:ℝ)) ≤ Real.sqrt ((n:ℝ)*G.labelledCopyCount (cycleGraph 4)/2) := by
      apply Real.le_sqrt_of_sq_le
      linarith only [re]
    simp only [Nat.cast_add,Nat.cast_ofNat,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [root]

theorem four_cycle_bound {n : ℕ} {G : SimpleGraph (Fin n)} (hf : (cycleGraph 6).Free G)
    (E : Finset (Fin n × Fin n))
    (cover : ∀ {x u v y}, G.Adj x u → G.Adj u v → G.Adj v y →
      x≠v → y≠u → x≠y → (x,y)∈E)
    {s : ℝ} (hs : 0<s) (size : (E.card:ℝ) ≤ (n:ℝ)^2*s^3) :
    let g := 1-(1/2:ℝ)^(1/3:ℝ)
    (G.edgeFinset.card:ℝ) ≤ s/2*(n:ℝ)^(4/3:ℝ) +
      g*Real.sqrt ((n:ℝ)*G.labelledCopyCount (cycleGraph 4)/2) + (12+3*g)*n := by
  classical
  obtain ⟨h,hk,hh⟩ := four_cycle_width hf
  have bound := codegree_tail_bound hf E cover hs size h
  dsimp only at bound ⊢
  have empty (v : Fin n) : univ.filter (fun z => z ≠ v ∧ h v < (G.neighborFinset v ∩ G.neighborFinset z).card) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨_,zv,big⟩ := mem_filter.mp hz
    exact big.not_ge (hk v z zv)
  simp only [empty,sum_empty,zero_div,sum_const_zero,add_zero] at bound
  have gp : 0≤1-(1/2:ℝ)^(1/3:ℝ) := sub_nonneg.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)).le
  linarith only [bound,mul_le_mul_of_nonneg_left hh gp]

open Filter in
theorem four_cycles_eventually {a b : ℝ} (ha : 0<a) (bp : 0<b)
    (hb : 2*(1-(1/2:ℝ)^(1/3:ℝ))*b < 2*a-1) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (cycleGraph 6).Free G →
      a*(n:ℝ)^(4/3:ℝ) < G.edgeFinset.card →
      2*b^2*(n:ℝ)^(5/3:ℝ) < G.labelledCopyCount (cycleGraph 4) := by
  classical
  let g := 1-(1/2:ℝ)^(1/3:ℝ)
  have gp : 0<g := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
  have g2 : 0<2*g := by positivity
  change 2*g*b < 2*a-1 at hb
  have start : b < (2*a-1)/(2*g) := (lt_div_iff₀ g2).mpr (by linarith only [hb])
  obtain ⟨d,bd,dh⟩ := exists_between start
  have hd : 2*g*d < 2*a-1 := by linarith only [(lt_div_iff₀ g2).mp dh]
  have tow : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [squared_mass_eventually ha hd, tow.eventually_gt_atTop (3/(d-b)),
    eventually_ge_atTop (1:ℕ)] with n heavy hn hn1
  intro G hf edge
  obtain ⟨h,hk,hl⟩ := four_cycle_width hf
  have mass := heavy G hf edge h
  dsimp only at mass
  have empty (v : Fin n) : univ.filter (fun z => z ≠ v ∧ h v < (G.neighborFinset v ∩ G.neighborFinset z).card) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨_,zv,big⟩ := mem_filter.mp hz
    exact big.not_ge (hk v z zv)
  simp only [empty,sum_empty,zero_div,sum_const_zero,add_zero] at mass
  have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have p4 : 0<(n:ℝ)^(4/3:ℝ) := Real.rpow_pos_of_pos np _
  have eq4 : (n:ℝ)^(4/3:ℝ) = (n:ℝ)*(n:ℝ)^(1/3:ℝ) := by
    rw [show (4/3:ℝ)=1+1/3 by norm_num,Real.rpow_add np,Real.rpow_one]
  have low : 3*(n:ℝ) < (d-b)*((n:ℝ)^(4/3:ℝ)) := by
    rw [eq4]
    have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ (sub_pos.mpr bd)).mp hn) np
    linarith only [h]
  let x := (n:ℝ)*G.labelledCopyCount (cycleGraph 4)/2
  have root : b*(n:ℝ)^(4/3:ℝ) < Real.sqrt x := by
    dsimp [x]; linarith only [hl,low,mass]
  have xnon : 0≤x := by unfold x; positivity
  have sq : (b*(n:ℝ)^(4/3:ℝ))^2 < x := by
    rw [← Real.sq_sqrt xnon]
    exact pow_lt_pow_left₀ root (mul_pos bp p4).le (by decide : 2 ≠ 0)
  have eq : ((n:ℝ)^(4/3:ℝ))^2 = (n:ℝ)*(n:ℝ)^(5/3:ℝ) := by
    rw [← Real.rpow_mul_natCast np.le,show (4/3:ℝ)*(2:ℕ)=1+5/3 by norm_num,
      Real.rpow_add np,Real.rpow_one]
  rw [mul_pow,eq] at sq
  dsimp only [x] at sq
  apply lt_of_mul_lt_mul_left (a := (n:ℝ)) _ np.le
  linarith only [sq]

theorem trim_degrees {V : Type*} [Fintype V] (G : SimpleGraph V) (B : V → ℕ) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, H.degree v ≤ G.degree v - B v) ∧
      G.edgeFinset.card ≤ H.edgeFinset.card + ∑ v, B v := by
  classical
  have sel (v : V) : ∃ t ⊆ G.incidenceFinset v, t.card = min (B v) (G.degree v) := by
    apply exists_subset_card_eq
    rw [card_incidenceFinset_eq_degree]
    exact min_le_right _ _
  choose t ht ct using sel
  let S := univ.biUnion t
  let H := G.deleteEdges (S : Set (Sym2 V))
  letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have inc (v : V) : t v ⊆ S := fun e he => mem_biUnion.mpr ⟨v,mem_univ _,he⟩
  refine ⟨H,G.deleteEdges_le _,?_,?_⟩
  · intro v
    have hh : H.incidenceFinset v ⊆ G.incidenceFinset v \ t v := by
      intro e he
      rw [incidenceFinset_eq_filter] at he
      obtain ⟨he,hv⟩ := mem_filter.mp he
      have mem : e ∈ G.edgeFinset ∧ e ∉ S := by
        simpa only [mem_edgeFinset,H,edgeSet_deleteEdges,Set.mem_sdiff,Finset.mem_coe] using he
      obtain ⟨hg,hs⟩ := mem
      exact mem_sdiff.mpr ⟨by rw [incidenceFinset_eq_filter]; exact mem_filter.mpr ⟨hg,hv⟩,
        fun h => hs (inc v h)⟩
    have b := card_le_card hh
    rw [card_sdiff_of_subset (ht v),card_incidenceFinset_eq_degree,
      card_incidenceFinset_eq_degree, ct] at b
    omega
  · have cardS : S.card ≤ ∑ v, B v :=
      (card_biUnion_le).trans (sum_le_sum (fun v _ => (ct v).le.trans (min_le_left _ _)))
    have eq : H.edgeFinset = G.edgeFinset \ S := by ext e; simp [H]
    rw [eq]
    have b := card_le_card (s := G.edgeFinset) (t := (G.edgeFinset \ S) ∪ S)
      (by intro e he; by_cases h : e ∈ S <;> simp [h,he])
    exact b.trans ((card_union_le _ _).trans (Nat.add_le_add_left cardS _))

theorem triangle_book_packing {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) {t : ℕ} (ht : 4 ≤ t) (x : V) :
    let N := G.neighborFinset x
    let Z := N.filter (fun a => t ≤ (N ∩ G.neighborFinset a).card)
    t * Z.card ≤ G.degree x := by
  classical
  let N := G.neighborFinset x
  let W := fun a => N ∩ G.neighborFinset a
  let Z := N.filter (fun a => t ≤ (W a).card)
  change t * Z.card ≤ _
  have pair : (Z : Set V).PairwiseDisjoint W := by
    intro a ha b hb ab
    apply Finset.disjoint_left.mpr
    intro w wa wb
    have hx (z : V) (hz : z ∈ Z) : G.Adj x z ∧ t ≤ (W z).card := by
      simpa only [Z,N,mem_filter,mem_neighborFinset] using hz
    have unpack {z w : V} (h : w ∈ W z) : G.Adj x w ∧ G.Adj z w := by
      simpa only [W,N,mem_inter,mem_neighborFinset] using h
    obtain ⟨xa,ac⟩ := hx a ha
    obtain ⟨xb,bc⟩ := hx b hb
    obtain ⟨xw,aw⟩ := unpack wa
    have bw := (unpack wb).2
    have fresh (s : Finset V) (z : V) (hs : s.card ≤ 3) (hz : t ≤ (W z).card) :
        ∃ u ∈ W z, u ∉ s := exists_mem_notMem_of_card_lt_card (by omega)
    obtain ⟨u,hu,nu⟩ := fresh {w,b} a (by simpa using (card_insert_le w {b}).trans (by simp)) ac
    obtain ⟨y,hy,ny⟩ := fresh {w,a,u} b (by
      have h := card_insert_le w {a,u}
      have g := card_insert_le a {u}
      simp only [card_singleton] at g
      omega) bc
    simp only [mem_insert,mem_singleton,not_or] at nu ny
    obtain ⟨xu,au⟩ := unpack hu
    obtain ⟨xy,by'⟩ := unpack hy
    apply no_six hf (x := x) (a := u) (b := a) (y := w) (c := b) (d := y)
      _ xu au.symm aw bw.symm by' xy.symm
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true,not_false_eq_true]
    exact ⟨⟨xu.ne,xa.ne,xw.ne,xb.ne,xy.ne⟩,⟨au.ne.symm,nu.1,nu.2,(Ne.symm ny.2.2)⟩,
      ⟨aw.ne,ab,(Ne.symm ny.2.1)⟩,⟨bw.ne.symm,(Ne.symm ny.1)⟩,by'.ne⟩
  have cov : Z.biUnion W ⊆ N := by
    intro y hy
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp ha).1
  have sz := card_le_card cov
  rw [card_biUnion pair] at sz
  have sm := sum_le_sum (s := Z) (fun a ha => (mem_filter.mp ha).2)
  simpa only [sum_const_nat, mul_comm, N, card_neighborFinset_eq_degree] using sm.trans sz

theorem prune_triangles {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) {t : ℕ} (ht : 4 ≤ t) :
    ∃ J : SimpleGraph V, J ≤ G ∧
      (∀ v z, J.Adj z v → (J.neighborFinset v ∩ J.neighborFinset z).card < t) ∧
      t * (G.edgeFinset.card - J.edgeFinset.card) ≤ G.edgeFinset.card := by
  classical
  let J : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ (G.neighborFinset x ∩ G.neighborFinset y).card < t
    symm := ⟨fun _ _ h => ⟨h.1.symm,by simpa only [inter_comm] using h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  letI : DecidableRel J.Adj := fun _ _ => Classical.propDecidable _
  have sub : J ≤ G := fun _ _ h => h.1
  have inc (v : V) : J.neighborFinset v ⊆ G.neighborFinset v := by
    intro x hx
    simp only [mem_neighborFinset] at hx ⊢
    exact sub hx
  refine ⟨J,sub,?_,?_⟩
  · intro v z h
    apply lt_of_le_of_lt (card_le_card (inter_subset_inter (inc _) (inc _)))
    simpa only [inter_comm] using h.2
  have row (x : V) : t * (G.degree x - J.degree x) ≤ G.degree x := by
    have h := triangle_book_packing hf ht x
    have eq : G.neighborFinset x \ J.neighborFinset x =
      (G.neighborFinset x).filter (fun a => t ≤ (G.neighborFinset x ∩ G.neighborFinset a).card) := by
      ext y
      simp only [mem_sdiff,mem_filter,mem_neighborFinset]
      change (_ ∧ ¬(_ ∧ _ < _)) ↔ _
      by_cases a : G.Adj x y <;> simp [a,not_lt]
    dsimp only at h
    rw [← eq,card_sdiff_of_subset (inc x),card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at h
    exact h
  have sm := sum_le_sum (s := univ) (fun x _ => row x)
  have eq : (∑ x, (G.degree x - J.degree x)) + ∑ x, J.degree x = ∑ x, G.degree x := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    apply Nat.sub_add_cancel
    simpa only [card_neighborFinset_eq_degree] using card_le_card (inc x)
  rw [← mul_sum,G.sum_degrees_eq_twice_card_edges] at sm
  rw [G.sum_degrees_eq_twice_card_edges,J.sum_degrees_eq_twice_card_edges] at eq
  have dif : ∑ x, (G.degree x-J.degree x) = 2*(G.edgeFinset.card-J.edgeFinset.card) := by omega
  rw [dif,mul_left_comm] at sm
  omega

theorem one_coordinate {P A B : Type*} (f : P → A) (g : P → B)
    (h : ∀ p q, f p = f q ∨ g p = g q) :
    (∀ p q, f p = f q) ∨ (∀ p q, g p = g q) := by
  classical
  by_cases eq : ∀ p q, f p = f q
  · exact Or.inl eq
  push Not at eq
  obtain ⟨r,s,rs⟩ := eq
  have same := (h r s).resolve_left rs
  have all (v : P) : g v = g r := by
    rcases h v r with hr | hr
    · exact ((h v s).resolve_left (fun hs => rs (hr.symm.trans hs))).trans same.symm
    · exact hr
  exact Or.inr (fun p q => (all p).trans (all q).symm)

theorem middle_fork {V : Type*} {G : SimpleGraph V} (hf : (cycleGraph 6).Free G)
    {x y a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (hax : G.Adj a x ∧ x ≠ b ∧ ¬G.Adj b x) (hby : G.Adj b y ∧ y ≠ a ∧ ¬G.Adj a y)
    (hcx : G.Adj c x ∧ x ≠ d ∧ ¬G.Adj d x) (hdy : G.Adj d y ∧ y ≠ c ∧ ¬G.Adj c y) :
    a=c ∨ b=d := by
  by_contra! bad
  obtain ⟨ax,xb,nbx⟩ := hax
  obtain ⟨by',ya,nay⟩ := hby
  obtain ⟨cx,xd,ndx⟩ := hcx
  obtain ⟨dy,yc,ncy⟩ := hdy
  apply no_six hf (x := x) (a := a) (b := b) (y := y) (c := d) (d := c)
    _ ax.symm ab by' dy.symm cd.symm cx
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true,not_false_eq_true]
  exact ⟨⟨ax.ne.symm,xb,(fun h => nay (h ▸ ax)),xd,cx.ne.symm⟩,
    ⟨ab.ne,ya.symm,(fun h => ndx (h ▸ ax)),bad.1⟩,
    ⟨by'.ne,bad.2,(fun h => nbx (h.symm ▸ cx))⟩,
    ⟨dy.ne.symm,yc⟩,cd.ne.symm⟩

theorem two_path_capacity {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) {H : SimpleGraph V} (sub : H ≤ G)
    (T : V → V → Finset V)
    (safe : ∀ {v u x}, x ∈ T v u → G.Adj u x ∧ x ≠ v ∧ ¬G.Adj v x)
    (light : ∀ {v u x}, x ∈ T v u → (G.neighborFinset v ∩ G.neighborFinset x).card ≤ 2)
    (E : Finset (V × V))
    (cover : ∀ {a b x y}, H.Adj a b → x ∈ T b a → y ∈ T a b → (x,y) ∈ E) :
    ∑ d : H.Dart, (T d.snd d.fst).card * (T d.fst d.snd).card ≤ 2*E.card := by
  classical
  let P := Sigma fun d : H.Dart => ↥(T d.snd d.fst) × ↥(T d.fst d.snd)
  let F (p : P) : V × V := (p.2.1.val,p.2.2.val)
  have fp {p q : P} (h : F p = F q) (a : p.1.fst=q.1.fst) (b : p.1.snd=q.1.snd) : p=q := by
    obtain ⟨d,⟨x,y⟩⟩ := p
    obtain ⟨z,⟨s,t⟩⟩ := q
    have eq : d=z := by ext <;> assumption
    subst z
    have eqx : x=s := Subtype.ext (congrArg Prod.fst h)
    have eqy : y=t := Subtype.ext (congrArg Prod.snd h)
    subst s
    subst t
    rfl
  have fiber (v : V × V) : (univ.filter (fun p : P => F p = v)).card ≤ 2 := by
    let A := univ.filter (fun p : P => F p = v)
    change A.card ≤ 2
    have e {p : P} (h : p ∈ A) : F p = v := (mem_filter.mp h).2
    have lx {p : P} (h : p ∈ A) : v.1 ∈ T p.1.snd p.1.fst := by
      rw [← e h]; exact p.2.1.prop
    have ry {p : P} (h : p ∈ A) : v.2 ∈ T p.1.fst p.1.snd := by
      rw [← e h]; exact p.2.2.prop
    have prop (p q : A) : p.val.1.fst=q.val.1.fst ∨ p.val.1.snd=q.val.1.snd :=
      middle_fork hf (sub p.val.1.adj) (sub q.val.1.adj) (safe (lx p.prop)) (safe (ry p.prop))
        (safe (lx q.prop)) (safe (ry q.prop))
    by_cases non : A.Nonempty
    · obtain ⟨r,hr⟩ := non
      rcases one_coordinate (fun p : A => p.val.1.fst) (fun p : A => p.val.1.snd) prop with ha|hb
      · apply le_trans _ (light (ry hr))
        apply card_le_card_of_injOn (fun p : P => p.1.snd)
        · intro p hp
          change p.1.snd ∈ (G.neighborFinset r.1.fst ∩ G.neighborFinset v.2)
          rw [mem_inter,mem_neighborFinset,mem_neighborFinset]
          have aa : p.1.fst = r.1.fst := ha ⟨p,hp⟩ ⟨r,hr⟩
          rw [← aa]
          exact ⟨sub p.1.adj,(safe (ry hp)).1.symm⟩
        · intro p hp q hq eq
          exact fp ((e hp).trans (e hq).symm) (ha ⟨p,hp⟩ ⟨q,hq⟩) eq
      · apply le_trans _ (light (lx hr))
        apply card_le_card_of_injOn (fun p : P => p.1.fst)
        · intro p hp
          change p.1.fst ∈ (G.neighborFinset r.1.snd ∩ G.neighborFinset v.1)
          rw [mem_inter,mem_neighborFinset,mem_neighborFinset]
          have bb : p.1.snd = r.1.snd := hb ⟨p,hp⟩ ⟨r,hr⟩
          rw [← bb]
          exact ⟨sub p.1.adj.symm,(safe (lx hp)).1.symm⟩
        · intro p hp q hq eq
          exact fp ((e hp).trans (e hq).symm) eq (hb ⟨p,hp⟩ ⟨q,hq⟩)
    · simp [Finset.not_nonempty_iff_eq_empty.mp non]
  have eq := card_eq_sum_card_fiberwise (s := (univ : Finset P)) (t := E) (f := F)
    (fun p _ => cover p.1.adj p.2.1.prop p.2.2.prop)
  have bound := sum_le_sum (s := E) (fun v _ => fiber v)
  rw [← eq] at bound
  simp only [card_univ,P,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,sum_const,
    nsmul_eq_mul,Nat.cast_id] at bound
  omega

theorem light_turns {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) (R : ℕ)
    (hr : ∀ v z, G.Adj z v → (G.neighborFinset v ∩ G.neighborFinset z).card ≤ R) :
    ∃ T : V → V → Finset V,
      (∀ {v u x}, x ∈ T v u → G.Adj u x ∧ x ≠ v ∧ ¬G.Adj v x) ∧
      (∀ {v u x}, x ∈ T v u → (G.neighborFinset v ∩ G.neighborFinset x).card ≤ 2) ∧
      ∀ u v, G.Adj u v → G.degree v ≤ (T u v).card + R + 2 := by
  classical
  let W := fun v x => G.neighborFinset v ∩ G.neighborFinset x
  let Q := fun u v => (G.neighborFinset v).filter (fun w => w ≠ u ∧ ¬G.Adj u w)
  let T := fun u v => (Q u v).filter (fun w => (W u w).card ≤ 2)
  have uq {u v w : V} (h : w ∈ Q u v) : G.Adj v w ∧ w ≠ u ∧ ¬G.Adj u w := by
    simpa only [Q,mem_filter,mem_neighborFinset] using h
  refine ⟨T,fun h => uq (mem_filter.mp h).1,fun h => (mem_filter.mp h).2,?_⟩
  intro u v uv
  let X := (Q u v).filter (fun w => 2 < (W u w).card)
  have cap : X.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ab
    obtain ⟨va,au,ca⟩ := uq (mem_filter.mp ha).1
    obtain ⟨vb,bu,cb⟩ := uq (mem_filter.mp hb).1
    have fresh {a : V} (h : a ∈ X) (s : Finset V) (sz : s.card ≤ 2) :
        ∃ z ∈ W u a, z ∉ s :=
      exists_mem_notMem_of_card_lt_card (sz.trans_lt (mem_filter.mp h).2)
    obtain ⟨z,hz,nz⟩ := fresh ha {v} (by simp)
    obtain ⟨w,hw,nw⟩ := fresh hb {v,z} ((card_insert_le _ _).trans (by simp))
    simp only [mem_insert, mem_singleton,not_or] at nz nw
    have unpack {a z : V} (h : z ∈ W u a) : G.Adj u z ∧ G.Adj z a := by
      obtain ⟨p,q⟩ := mem_inter.mp h
      rw [mem_neighborFinset] at p q
      exact ⟨p,q.symm⟩
    obtain ⟨uz,za⟩ := unpack hz
    obtain ⟨uw,wb⟩ := unpack hw
    exact nw.2 ((fork hf uv va vb uz uw za wb au bu nz nw.1 ca cb).resolve_left ab).symm
  have union : G.neighborFinset v ⊆ insert u (W v u ∪ T u v ∪ X) := by
    intro w hw
    by_cases e : w=u
    · exact mem_insert.mpr (Or.inl e)
    apply mem_insert_of_mem
    by_cases adj : G.Adj u w
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hw,by simpa only [mem_neighborFinset] using adj⟩))
    have q : w ∈ Q u v := mem_filter.mpr ⟨hw,e,adj⟩
    by_cases c : (W u w).card ≤ 2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨q,c⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨q,lt_of_not_ge c⟩)
  have sz := (card_le_card union).trans (card_insert_le _ _)
  have h1 := card_union_le (W v u) (T u v)
  have h2 := card_union_le (W v u ∪ T u v) X
  have h3 : (W v u).card ≤ R := hr v u uv
  rw [card_neighborFinset_eq_degree] at sz
  omega

theorem endpoint_support_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) {t : ℕ} (ht : 4 ≤ t) (E : Finset (V × V))
    (cover : ∀ {x a b y}, G.Adj x a → G.Adj a b → G.Adj b y →
      x ≠ b → y ≠ a → x ≠ y → (x,y) ∈ E) :
    (2 * (G.edgeFinset.card - G.edgeFinset.card/t - Fintype.card V*(t+1)))^3 ≤
      2 * (Fintype.card V)^2 * E.card := by
  classical
  obtain ⟨J,sub,r,lost⟩ := prune_triangles hf ht
  have hj : (cycleGraph 6).Free J := fun emb => hf (emb.trans ⟨Copy.ofLE J G sub⟩)
  obtain ⟨T,safe,light,q⟩ := light_turns hj (t-1) (fun v z a => Nat.le_sub_one_of_lt (r v z a))
  obtain ⟨H,hjsub,hd,he⟩ := trim_degrees J (fun _ => t+1)
  have quota {v u} (h : H.Adj v u) : H.degree u ≤ (T v u).card := by
    have h1 := hd u
    have h2 := q v u (hjsub h)
    omega
  have cap := two_path_capacity hj hjsub T safe light E (by
    intro a b x y ab hx hy
    obtain ⟨ax,xb,bx⟩ := safe hx
    obtain ⟨by',ya,ay⟩ := safe hy
    exact cover (sub ax.symm) (sub (hjsub ab)) (sub by') xb ya (fun e => ay (e ▸ ax)))
  have sr := sum_le_sum (s := univ) (fun (d : H.Dart) _ => Nat.mul_le_mul (quota d.adj.symm) (quota d.adj))
  have d := sr.trans cap
  have f : G.edgeFinset.card - J.edgeFinset.card ≤ G.edgeFinset.card/t :=
    (Nat.le_div_iff_mul_le (by omega : 0<t)).mpr (by simpa only [mul_comm] using lost)
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at he
  have eh : G.edgeFinset.card-G.edgeFinset.card/t-Fintype.card V*(t+1) ≤ H.edgeFinset.card := by omega
  calc
    _ ≤ (2 * H.edgeFinset.card)^3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 eh) 3
    _ ≤ _ := UpperDegree.sidorenko_three H
    _ ≤ (Fintype.card V)^2 * (2*E.card) := Nat.mul_le_mul_left _ d
    _ = _ := by ring

theorem inverse_sum_with {V : Type*} [Fintype V] (G : SimpleGraph V) (s : V → ℝ)
    (hs : ∀ v, 0 ≤ s v) :
    ∑ d : G.Dart, (1:ℝ) / (G.degree d.fst * s d.fst) ≤ ∑ v, (1:ℝ)/s v := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun d : G.Dart => d.fst)
    (s := univ) (t := univ) (fun _ _ => mem_univ _)
    (f := fun d : G.Dart => (1:ℝ) / (G.degree d.fst * s d.fst))]
  apply sum_le_sum
  intro v _
  have eq : ∑ d ∈ (univ.filter (fun d : G.Dart => d.fst=v)), (1:ℝ)/(G.degree d.fst*s d.fst) =
      ∑ _d ∈ (univ.filter (fun d : G.Dart => d.fst=v)), (1:ℝ)/(G.degree v*s v) := by
    apply sum_congr rfl
    intro d hd
    rw [(mem_filter.mp hd).2]
  rw [eq,sum_const,nsmul_eq_mul]
  have fiber : (univ.filter (fun d : G.Dart => d.fst=v)).card = G.degree v := by
    convert! G.dart_fst_fiber_card_eq_degree v using 3
  rw [fiber]
  by_cases z : G.degree v=0
  · simp [z,hs]
  · have a : (G.degree v:ℝ) ≠ 0 := by exact_mod_cast z
    rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ a, one_mul,one_div]

theorem sided_tree {V : Type*} [Fintype V] {G : SimpleGraph V} {L R : Finset V}
    (bip : G.IsBipartiteWith (L : Set V) (R : Set V)) :
    2 * G.edgeFinset.card^3 ≤ (L.card*R.card) * ∑ d : G.Dart, G.degree d.fst * G.degree d.snd := by
  classical
  by_cases zero : G.edgeFinset.card=0
  · simp [zero]
  obtain ⟨d⟩ : Nonempty G.Dart := Fintype.card_pos_iff.mp (by
    rw [G.dart_card_eq_twice_card_edges]; omega)
  have pos : 0 < L.card ∧ 0 < R.card := by
    rcases bip.mem_of_adj d.adj with ⟨l,r⟩|⟨r,l⟩ <;>
      exact ⟨card_pos.mpr ⟨_,l⟩,card_pos.mpr ⟨_,r⟩⟩
  let s (v : V) : ℝ := (if v ∈ L then (L.card:ℝ) else 0) + (if v ∈ R then (R.card:ℝ) else 0)
  have hs (v : V) : 0 ≤ s v := by unfold s; split_ifs <;> positivity
  have hl {v : V} (h : v ∈ L) : s v=L.card := by
    have nr : v ∉ R := fun hr => Set.disjoint_left.mp bip.disjoint h hr
    simp [s,h,nr]
  have hr {v : V} (h : v ∈ R) : s v=R.card := by
    have nl : v ∉ L := fun h' => Set.disjoint_left.mp bip.disjoint h' h
    simp [s,h,nl]
  have inv : ∑ v, (1:ℝ)/s v = 2 := by
    have point (v : V) : 1/s v = (if v ∈ L then (1:ℝ)/L.card else 0) +
        (if v ∈ R then (1:ℝ)/R.card else 0) := by
      by_cases l : v ∈ L <;> by_cases r : v ∈ R
      · exact False.elim (Set.disjoint_left.mp bip.disjoint l r)
      all_goals simp [s,l,r]
    simp_rw [point,sum_add_distrib,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
    have lp : (L.card:ℝ) ≠ 0 := by exact_mod_cast pos.1.ne'
    have rp : (R.card:ℝ) ≠ 0 := by exact_mod_cast pos.2.ne'
    simp [lp,rp]
    <;> norm_num
  have one := inverse_sum_with G s hs
  rw [inv] at one
  have two : (∑ d : G.Dart, (1:ℝ)/(G.degree d.snd*s d.snd)) ≤ 2 := by
    convert one using 1
    exact Equiv.sum_comp ((Dart.symm_involutive (G := G)).toPerm _)
      (fun d : G.Dart => (1:ℝ)/(G.degree d.fst*s d.fst))
  let e : ℝ := G.edgeFinset.card
  have ep : 0 ≤ e := by unfold e; positivity
  have dg {u v : V} (h : G.Adj u v) : 0 < (G.degree u:ℝ)*s u := by
    have dp : (0:ℝ) < G.degree u := by exact_mod_cast (G.degree_pos_iff_exists_adj u).mpr ⟨v,h⟩
    apply mul_pos dp
    rcases bip.mem_of_adj h with ⟨l,_⟩|⟨r,_⟩
    · rw [hl l]; exact_mod_cast pos.1
    · rw [hr r]; exact_mod_cast pos.2
  have row (d : G.Dart) :
      3*e^2-e^3*((1:ℝ)/(G.degree d.fst*s d.fst))-e^3*((1:ℝ)/(G.degree d.snd*s d.snd)) ≤
        ((L.card:ℝ)*R.card)*((G.degree d.fst:ℝ)*G.degree d.snd) := by
    have raw := UpperDegree.cubic_edge_lower (dg d.adj) (dg d.adj.symm) ep
    simp only [← mul_div_assoc,mul_one]
    apply le_trans raw
    rcases bip.mem_of_adj d.adj with ⟨l,r⟩|⟨r,l⟩
    · rw [hl l,hr r]; exact (by ring_nf : _ = _).le
    · rw [hr r,hl l]; exact (by ring_nf : _ = _).le
  have sm := sum_le_sum (s := univ) (fun d _ => row d)
  simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,G.dart_card_eq_twice_card_edges,
    Nat.cast_mul,Nat.cast_ofNat] at sm
  change 3*(2*e * e^2) - _ - _ ≤ _ at sm
  have result : 2*e^3 ≤ ((L.card:ℝ)*R.card) * ∑ d : G.Dart, (G.degree d.fst:ℝ)*G.degree d.snd := by
    nlinarith only [sm,mul_le_mul_of_nonneg_left one (pow_nonneg ep 3),
      mul_le_mul_of_nonneg_left two (pow_nonneg ep 3)]
  unfold e at result
  exact_mod_cast result

theorem bipartite_rectangle {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hf : (cycleGraph 6).Free G) {L R : Finset V}
    (bip : G.IsBipartiteWith (L : Set V) (R : Set V)) :
    (G.edgeFinset.card - 2 * Fintype.card V)^3 ≤ 2*(L.card*R.card)^2 := by
  classical
  have noTriangle (v z : V) (zv : G.Adj z v) : (G.neighborFinset v ∩ G.neighborFinset z).card ≤ 0 := by
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    simp only [mem_inter,mem_neighborFinset] at ha
    rcases bip.mem_of_adj zv with ⟨l,r⟩|⟨r,l⟩
    · exact Set.disjoint_left.mp bip.disjoint (bip.mem_of_mem_adj' r ha.1.symm) (bip.mem_of_mem_adj l ha.2)
    · exact Set.disjoint_left.mp bip.disjoint (bip.mem_of_mem_adj' r ha.2.symm) (bip.mem_of_mem_adj l ha.1)
  obtain ⟨T,safe,light,q⟩ := light_turns hf 0 noTriangle
  obtain ⟨H,sub,hd,he⟩ := trim_degrees G (fun _ => 2)
  have hb : H.IsBipartiteWith (L : Set V) (R : Set V) := ⟨bip.disjoint,fun _ _ h => bip.mem_of_adj (sub h)⟩
  let E := (L ×ˢ R) ∪ (R ×ˢ L)
  have cap := two_path_capacity hf sub T safe light E (by
    intro a b x y ab hx hy
    have ax := (safe hx).1
    have by' := (safe hy).1
    rcases hb.mem_of_adj ab with ⟨l,r⟩|⟨r,l⟩
    · exact mem_union_right _ (mem_product.mpr ⟨bip.mem_of_mem_adj l ax,bip.mem_of_mem_adj' r by'.symm⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨bip.mem_of_mem_adj' r ax.symm,bip.mem_of_mem_adj l by'⟩))
  have cardE : E.card ≤ 2*(L.card*R.card) := by
    have h := card_union_le (L ×ˢ R) (R ×ˢ L)
    simp only [card_product] at h
    unfold E
    nlinarith only [h]
  have quota {v u} (h : H.Adj v u) : H.degree u ≤ (T v u).card := by
    have h1 := hd u
    have h2 := q v u (sub h)
    omega
  have d := (sum_le_sum (s := univ) (fun (d : H.Dart) _ =>
    Nat.mul_le_mul (quota d.adj.symm) (quota d.adj))).trans cap
  have final := (sided_tree hb).trans (Nat.mul_le_mul_left (L.card*R.card)
    (d.trans (Nat.mul_le_mul_left 2 cardE)))
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at he
  have edges : G.edgeFinset.card-2*Fintype.card V ≤ H.edgeFinset.card := by omega
  apply le_trans (Nat.pow_le_pow_left edges 3)
  nlinarith only [final]

theorem threshold_rational :
    let C := 3*(Real.sqrt 5-2)/(Real.sqrt 5-1)^(4/3:ℝ)
    let g := 1-(1/2:ℝ)^(1/3:ℝ)
    2*g*(16417/100000:ℝ) < 2*C-1 := by
  let x := Real.sqrt 5
  let C := 3*(x-2)/(x-1)^(4/3:ℝ)
  let z := (1/2:ℝ)^(1/3:ℝ)
  change 2*(1-z)*(16417/100000:ℝ) < 2*C-1
  have xs : x^2 = 5 := Real.sq_sqrt (by norm_num)
  have xp : 0≤x := Real.sqrt_nonneg _
  have xl : (2236067977/1000000000:ℝ) < x := by nlinarith
  have pos : 0<x-1 := by linarith
  have base : ((x-1)^(4/3:ℝ))^3 = (x-1)^4 := by
    rw [← Real.rpow_mul_natCast pos.le]
    norm_num
  have cc : C^3 = 27*(5*x-11)/32 := by
    unfold C
    rw [div_pow,base]
    field_simp
    linear_combination (1323 - 1809*x + 837*x^2 - 135*x^3) * xs
  have low : (5338695/10000000:ℝ) < C := by
    apply lt_of_not_ge
    intro bad
    have cube := pow_le_pow_left₀ (show 0≤C by
      unfold C; exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.rpow_nonneg pos.le _)) bad 3
    rw [cc] at cube
    linarith
  have zcube : z^3 = 1/2 := by
    unfold z
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have zl : (7937/10000:ℝ)<z := by
    apply lt_of_not_ge
    intro bad
    have cube := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) bad 3
    rw [zcube] at cube
    norm_num at cube
  linarith

end UpperTurns

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Filter SimpleGraph
open scoped Classical Topology

/-- The lower side along the orders required by the parent. -/
def H1 : Prop :=
  let C := 3 * (Real.sqrt 5 - 2) / (Real.sqrt 5 - 1) ^ (4/3 : ℝ)
  ∀ a : ℝ, a < C → ∀ᶠ k : ℕ in atTop,
    a < (extremalNumber (2*k^3) (cycleGraph 6) : ℝ) / ((2*k^3 : ℕ) : ℝ) ^ (4/3 : ℝ)

/-- The upper side only on extremal graphs passing every induced-subgraph test. -/
def H2 : Prop :=
  let C := 3 * (Real.sqrt 5 - 2) / (Real.sqrt 5 - 1) ^ (4/3 : ℝ)
  let cost := fun n : ℕ => (n : ℝ) ^ (4/3 : ℝ)
  let weight := fun n : ℕ => 1 + Real.log ((n : ℝ) + 1)
  ∀ a : ℝ, C < a → ∃ b : ℝ, 0 < b ∧ 2*(1-(1/2:ℝ)^(1/3:ℝ))*b < 2*a-1 ∧
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (cycleGraph 6).Free G → G.edgeFinset.card = extremalNumber n (cycleGraph 6) →
    (∀ S : Finset (Fin n),
      (((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) / cost S.card) * weight S.card ≤
        ((G.edgeFinset.card : ℝ) / cost n) * weight n) →
    (∀ h : Fin n → ℕ,
      let c := fun v z => (G.neighborFinset v ∩ G.neighborFinset z).card
      let Z := fun v => Finset.univ.filter (fun z => z ≠ v ∧ h v < c v z)
      b*cost n < (∑ v, (h v:ℝ)) +
        ∑ v, (∑ z ∈ Z v, (c v z:ℝ)*((c v z-h v:ℕ):ℝ))/(G.degree v:ℝ)) →
    2*b^2*(n:ℝ)^(5/3:ℝ) < G.labelledCopyCount (cycleGraph 4) →
    (G.edgeFinset.card : ℝ) ≤ a * cost n

theorem extremal_witness {n : ℕ} (h : 0 < extremalNumber n (cycleGraph 6)) :
    ∃ G : SimpleGraph (Fin n), (cycleGraph 6).Free G ∧
      G.edgeFinset.card = extremalNumber n (cycleGraph 6) := by
  classical
  have hx : extremalNumber n (cycleGraph 6) - 1 <
      extremalNumber (Fintype.card (Fin n)) (cycleGraph 6) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨G,dec,hf,hed⟩ := (lt_extremalNumber_iff (cycleGraph 6) _).1 hx
  have upper := card_edgeFinset_le_extremalNumber hf
  simp only [Fintype.card_fin] at upper
  refine ⟨G,hf,?_⟩
  have hh : G.edgeFinset.card = extremalNumber n (cycleGraph 6) := by omega
  have inst : dec = fun x y => Classical.propDecidable (G.Adj x y) := Subsingleton.elim _ _
  subst dec
  exact hh

/-- For any nondecreasing divergent weight, running maxima preserve strict density
excess on unbounded orders. The statement uses an arbitrary density sequence. -/
theorem record_transfer (f w : ℕ → ℝ) {a : ℝ} (ha : 0 < a)
    (wp : ∀ n, 0 < w n) (wm : Monotone w) (wt : Tendsto w atTop atTop)
    (test : ∀ᶠ m : ℕ in atTop,
      (∀ i ≤ m, f i * w i ≤ f m * w m) → f m ≤ a) :
    ∀ᶠ n : ℕ in atTop, f n ≤ a := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 test
  let score := fun n => f n * w n
  obtain ⟨u,_,hub⟩ := (Finset.range (N+1)).exists_max_image score (by simp)
  filter_upwards [wt.eventually_ge_atTop (score u / a)] with n hn
  obtain ⟨m,hm,hmx⟩ := (Finset.range (n+1)).exists_max_image score (by simp)
  have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have hrec : ∀ i ≤ n, score i ≤ score m := fun i hi =>
    hmx i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have bound : score m ≤ a * w n := by
    by_cases hbig : N ≤ m
    · exact (mul_le_mul_of_nonneg_right (hN m hbig (fun i hi => hrec i (hi.trans hmn)))
        (wp _).le).trans (mul_le_mul_of_nonneg_left (wm hmn) ha.le)
    · exact (hub m (Finset.mem_range.mpr (by omega))).trans
        (by simpa [mul_comm] using (div_le_iff₀ ha).1 hn)
  exact le_of_mul_le_mul_right ((hrec n le_rfl).trans bound) (wp n)

theorem record_upper (h : H2) (a : ℝ)
    (ha : 3 * (Real.sqrt 5 - 2) / (Real.sqrt 5 - 1) ^ (4/3 : ℝ) < a) (apos : 0 < a) :
    ∀ᶠ n : ℕ in atTop, (extremalNumber n (cycleGraph 6) : ℝ) / (n : ℝ) ^ (4/3 : ℝ) ≤ a := by
  classical
  let cost := fun n : ℕ => (n : ℝ) ^ (4/3 : ℝ)
  let w := fun n : ℕ => 1 + Real.log ((n : ℝ) + 1)
  let f := fun n : ℕ => (extremalNumber n (cycleGraph 6) : ℝ) / cost n
  have wp : ∀ n, 0 < w n := by
    intro n
    have h1 : (1 : ℝ) ≤ n + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    dsimp [w]
    linarith [Real.log_nonneg h1]
  have wm : Monotone w := by
    intro i j hij
    dsimp [w]
    exact add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)) _
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  apply record_transfer f w apos wp wm (tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp ht))
  obtain ⟨b,bp,hb,test⟩ := h a ha
  filter_upwards [test, UpperTurns.squared_mass_eventually apos hb,
    UpperTurns.four_cycles_eventually apos bp hb] with n hn heavy squares
  intro rec
  by_contra! high
  have npos : 0 < n := by
    by_contra! bad
    have ez : n = 0 := by omega
    simp [ez,f,cost,Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)] at high
    linarith
  have hs : 0 < cost n := Real.rpow_pos_of_pos (by exact_mod_cast npos) _
  have hex : 0 < extremalNumber n (cycleGraph 6) := by
    by_contra! bad
    have ez : extremalNumber n (cycleGraph 6) = 0 := by omega
    simp [f,ez] at high
    linarith
  obtain ⟨G,hf,he⟩ := extremal_witness hex
  have bal : ∀ S : Finset (Fin n),
      (((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) / cost S.card) * w S.card ≤
        ((G.edgeFinset.card : ℝ) / cost n) * w n := by
    intro S
    have hfs : (cycleGraph 6).Free (G.induce (S : Set (Fin n))) := fun emb =>
      hf (emb.trans ⟨Copy.induce G (S : Set (Fin n))⟩)
    have hc := card_edgeFinset_le_extremalNumber hfs
    change (G.induce (S : Set (Fin n))).edgeFinset.card ≤ extremalNumber (Fintype.card S) (cycleGraph 6) at hc
    rw [Fintype.card_coe] at hc
    rw [he]
    apply le_trans _ (rec S.card (by simpa using S.card_le_univ))
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by unfold cost; positivity)) (wp _).le
  have highG : a * cost n < G.edgeFinset.card := by
    rw [he]
    exact (lt_div_iff₀ hs).mp high
  have he' := hn G hf he bal (heavy G hf highG) (squares G hf highG)
  rw [he] at he'
  exact (not_le.mpr high) ((div_le_iff₀ hs).2 he')

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro hlo hup
  let C := 3 * (Real.sqrt 5 - 2) / (Real.sqrt 5 - 1) ^ (4/3 : ℝ)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have ht := Real.sqrt_nonneg 5
  have hx : 2 < Real.sqrt 5 := by nlinarith
  have hsub : 0 < Real.sqrt 5 - 2 := by linarith
  have hbase : 0 < Real.sqrt 5 - 1 := by linarith
  have cp : 0 < C := div_pos (mul_pos (by norm_num) hsub) (Real.rpow_pos_of_pos hbase _)
  refine ⟨C,cp, tendsto_order.2 ⟨fun a ha => hlo a ha, ?_⟩⟩
  intro a ha
  obtain ⟨b,hb,ba⟩ := exists_between ha
  have top : Tendsto (fun k : ℕ => 2*k^3) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    change k ≤ 2*k^3
    by_cases h0 : k = 0
    · simp [h0]
    · have hk := le_self_pow₀ (show 1 ≤ k by omega) (show 3 ≠ 0 by decide)
      omega
  filter_upwards [top.eventually (record_upper hup b hb (cp.trans hb))] with k hk using hk.trans_lt ba

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1
