import OMAStatements.S_mo_336416
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_336416

open Finset

section Geom
variable (P : AxiomaticProjectivePlane)

theorem line_eq {p r : P.Point} {L M : P.Line} (h : p ≠ r) (hpL : P.Inc p L) (hrL : P.Inc r L)
    (hpM : P.Inc p M) (hrM : P.Inc r M) : L = M :=
  (P.join_unique p r h).unique ⟨hpL, hrL⟩ ⟨hpM, hrM⟩

theorem point_eq {p r : P.Point} {L M : P.Line} (h : L ≠ M) (hpL : P.Inc p L) (hpM : P.Inc p M)
    (hrL : P.Inc r L) (hrM : P.Inc r M) : p = r :=
  (P.meet_unique L M h).unique ⟨hpL, hpM⟩ ⟨hrL, hrM⟩

theorem nonempty_line : Nonempty P.Line := by
  obtain ⟨a, b, -, -, hab, -⟩ := P.exists_quadrangle
  exact ⟨(P.join_unique a b hab).exists.choose⟩

theorem nonempty_point : Nonempty P.Point := by
  obtain ⟨a, -⟩ := P.exists_quadrangle
  exact ⟨a⟩

open Classical in
noncomputable def joinT (p r : P.Point) : P.Line :=
  if h : p = r then Classical.choice (nonempty_line P) else (P.join_unique p r h).exists.choose

open Classical in
noncomputable def meetT (L M : P.Line) : P.Point :=
  if h : L = M then Classical.choice (nonempty_point P) else (P.meet_unique L M h).exists.choose

theorem joinT_spec {p r : P.Point} (h : p ≠ r) :
    P.Inc p (joinT P p r) ∧ P.Inc r (joinT P p r) := by
  unfold joinT; rw [dif_neg h]; exact (P.join_unique p r h).exists.choose_spec

theorem joinT_eq {p r : P.Point} {L : P.Line} (h : p ≠ r) (hp : P.Inc p L) (hr : P.Inc r L) :
    joinT P p r = L :=
  line_eq P h (joinT_spec P h).1 (joinT_spec P h).2 hp hr

theorem meetT_spec {L M : P.Line} (h : L ≠ M) :
    P.Inc (meetT P L M) L ∧ P.Inc (meetT P L M) M := by
  unfold meetT; rw [dif_neg h]; exact (P.meet_unique L M h).exists.choose_spec

theorem meetT_eq {L M : P.Line} {p : P.Point} (h : L ≠ M) (hL : P.Inc p L) (hM : P.Inc p M) :
    meetT P L M = p :=
  point_eq P h (meetT_spec P h).1 (meetT_spec P h).2 hL hM

theorem exists_line_off (p : P.Point) : ∃ L : P.Line, ¬ P.Inc p L := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hL⟩ := P.exists_quadrangle
  by_contra hcon
  push Not at hcon
  have h1 : joinT P a b ≠ joinT P a c := by
    intro h; apply (hL (joinT P a b)).1
    refine ⟨(joinT_spec P hab).1, (joinT_spec P hab).2, ?_⟩; rw [h]; exact (joinT_spec P hac).2
  have h2 : joinT P a b ≠ joinT P b c := by
    intro h; apply (hL (joinT P a b)).1
    refine ⟨(joinT_spec P hab).1, (joinT_spec P hab).2, ?_⟩; rw [h]; exact (joinT_spec P hbc).2
  have ea : a = p := point_eq P h1 (joinT_spec P hab).1 (joinT_spec P hac).1 (hcon _) (hcon _)
  have eb : b = p := point_eq P h2 (joinT_spec P hab).2 (joinT_spec P hbc).1 (hcon _) (hcon _)
  exact hab (ea.trans eb.symm)

theorem diag_off {x y z w : P.Point} {L M : P.Line} (hxz : x ≠ z) (hyw : y ≠ w)
    (h3 : ∀ N : P.Line, ¬ (P.Inc x N ∧ P.Inc y N ∧ P.Inc z N) ∧
      ¬ (P.Inc x N ∧ P.Inc y N ∧ P.Inc w N) ∧
      ¬ (P.Inc x N ∧ P.Inc z N ∧ P.Inc w N) ∧ ¬ (P.Inc y N ∧ P.Inc z N ∧ P.Inc w N))
    (hx : P.Inc x L) (hy : P.Inc y L) (hz : P.Inc z M) (hw : P.Inc w M)
    (hcon : ∀ p, ¬ P.Inc p L → P.Inc p M) : False := by
  have hA := joinT_spec P hxz
  have hB := joinT_spec P hyw
  have hAB : joinT P x z ≠ joinT P y w := by
    intro h; rw [← h] at hB; exact (h3 _).1 ⟨hA.1, hB.1, hA.2⟩
  have hp := meetT_spec P hAB
  by_cases hpL : P.Inc (meetT P (joinT P x z) (joinT P y w)) L
  · have hLA : L ≠ joinT P x z := by
      intro h; rw [← h] at hA; exact (h3 L).1 ⟨hx, hy, hA.2⟩
    have := point_eq P hLA hpL hp.1 hx hA.1
    rw [this] at hp
    exact (h3 _).2.1 ⟨hp.2, hB.1, hB.2⟩
  · have hpM := hcon _ hpL
    have hMA : M ≠ joinT P x z := by
      intro h; rw [← h] at hA; exact (h3 M).2.2.1 ⟨hA.1, hz, hw⟩
    have := point_eq P hMA hpM hp.1 hz hA.2
    rw [this] at hp
    exact (h3 _).2.2.2 ⟨hB.1, hp.2, hB.2⟩

theorem exists_point_off (L M : P.Line) : ∃ p : P.Point, ¬ P.Inc p L ∧ ¬ P.Inc p M := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hL⟩ := P.exists_quadrangle
  by_contra hcon
  push Not at hcon
  have dg := fun (x y z w : P.Point) (hxz : x ≠ z) (hyw : y ≠ w)
    (h3 : ∀ N : P.Line, ¬ (P.Inc x N ∧ P.Inc y N ∧ P.Inc z N) ∧ ¬ (P.Inc x N ∧ P.Inc y N ∧ P.Inc w N) ∧
      ¬ (P.Inc x N ∧ P.Inc z N ∧ P.Inc w N) ∧ ¬ (P.Inc y N ∧ P.Inc z N ∧ P.Inc w N))
    (hx : P.Inc x L) (hy : P.Inc y L) (hz : P.Inc z M) (hw : P.Inc w M) =>
    diag_off P hxz hyw h3 hx hy hz hw hcon
  by_cases ha : P.Inc a L <;> by_cases hb : P.Inc b L <;> by_cases hc : P.Inc c L <;> by_cases hd : P.Inc d L
  all_goals first
    | exact (hL L).1 ⟨ha, hb, hc⟩
    | exact (hL M).1 ⟨hcon _ ha, hcon _ hb, hcon _ hc⟩
    | exact (hL L).2.1 ⟨ha, hb, hd⟩
    | exact (hL M).2.1 ⟨hcon _ ha, hcon _ hb, hcon _ hd⟩
    | exact (hL L).2.2.1 ⟨ha, hc, hd⟩
    | exact (hL M).2.2.1 ⟨hcon _ ha, hcon _ hc, hcon _ hd⟩
    | exact (hL L).2.2.2 ⟨hb, hc, hd⟩
    | exact (hL M).2.2.2 ⟨hcon _ hb, hcon _ hc, hcon _ hd⟩
    | exact dg a b c d hac hbd (fun N => by have := hL N; tauto) ha hb (hcon _ hc) (hcon _ hd)
    | exact dg a c b d hab hcd (fun N => by have := hL N; tauto) ha hc (hcon _ hb) (hcon _ hd)
    | exact dg a d b c hab hcd.symm (fun N => by have := hL N; tauto) ha hd (hcon _ hb) (hcon _ hc)
    | exact dg b c a d hab.symm hcd (fun N => by have := hL N; tauto) hb hc (hcon _ ha) (hcon _ hd)
    | exact dg b d a c hab.symm hcd.symm (fun N => by have := hL N; tauto) hb hd (hcon _ ha) (hcon _ hc)
    | exact dg c d a b hac.symm hbd.symm (fun N => by have := hL N; tauto) hc hd (hcon _ ha) (hcon _ hb)

theorem mem_pointsOn [Fintype P.Point] {x : P.Point} {L : P.Line} :
    x ∈ pointsOn P L ↔ P.Inc x L := by
  classical
  simp [pointsOn]

theorem mem_linesThrough [Fintype P.Line] {p : P.Point} {L : P.Line} :
    L ∈ linesThrough P p ↔ P.Inc p L := by
  classical
  simp [linesThrough]

theorem card_lines_eq [Fintype P.Point] [Fintype P.Line] (p : P.Point) (L : P.Line)
    (h : ¬ P.Inc p L) : (linesThrough P p).card = (pointsOn P L).card := by
  symm
  refine Finset.card_bij (fun x _ => joinT P p x) ?_ ?_ ?_
  · intro x hx
    have hne : p ≠ x := by rintro rfl; exact h ((mem_pointsOn P).1 hx)
    exact (mem_linesThrough P).2 (joinT_spec P hne).1
  · intro x hx y hy hxy
    have hx' := (mem_pointsOn P).1 hx
    have hy' := (mem_pointsOn P).1 hy
    have hne : p ≠ x := by rintro rfl; exact h hx'
    have hne' : p ≠ y := by rintro rfl; exact h hy'
    by_contra hne2
    have e1 := (joinT_spec P hne).2
    have e2 := (joinT_spec P hne').2
    rw [← hxy] at e2
    have := line_eq P hne2 hx' hy' e1 e2
    apply h; rw [this]; exact (joinT_spec P hne).1
  · intro N hN
    have hpN := (mem_linesThrough P).1 hN
    have hNL : N ≠ L := by rintro rfl; exact h hpN
    have hm := meetT_spec P hNL
    have hne : p ≠ meetT P N L := by intro e; rw [← e] at hm; exact h hm.2
    exact ⟨meetT P N L, (mem_pointsOn P).2 hm.2, joinT_eq P hne hpN hm.1⟩

theorem part1_gen [Fintype P.Point] [Fintype P.Line] (q : ℕ) (hq : HasOrder P q) :
    (∀ L : P.Line, (pointsOn P L).card = q + 1) ∧
      (∀ p : P.Point, (linesThrough P p).card = q + 1) ∧
      Fintype.card P.Point = q ^ 2 + q + 1 ∧
      Fintype.card P.Line = q ^ 2 + q + 1 := by
  classical
  obtain ⟨_, L0, hL0⟩ := hq
  have hLines : ∀ L : P.Line, (pointsOn P L).card = q + 1 := by
    intro L
    obtain ⟨p, h1, h2⟩ := exists_point_off P L L0
    rw [← card_lines_eq P p L h1, card_lines_eq P p L0 h2, hL0]
  have hPts : ∀ p : P.Point, (linesThrough P p).card = q + 1 := by
    intro p
    obtain ⟨L, h⟩ := exists_line_off P p
    rw [card_lines_eq P p L h, hLines]
  refine ⟨hLines, hPts, ?_, ?_⟩
  · obtain ⟨p0⟩ := nonempty_point P
    have h1 : (univ.erase p0).card = ∑ L ∈ linesThrough P p0,
        ((univ.erase p0).filter (fun x => joinT P p0 x = L)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx =>
        (mem_linesThrough P).2 (joinT_spec P (Ne.symm (Finset.ne_of_mem_erase hx))).1)
    have h2 : ∀ L ∈ linesThrough P p0,
        ((univ.erase p0).filter (fun x => joinT P p0 x = L)).card = q := by
      intro L hL
      have hL' := (mem_linesThrough P).1 hL
      have : (univ.erase p0).filter (fun x => joinT P p0 x = L) = (pointsOn P L).erase p0 := by
        ext x
        simp only [mem_filter, mem_erase, mem_univ, and_true, mem_pointsOn]
        constructor
        · rintro ⟨hx, rfl⟩; exact ⟨hx, (joinT_spec P (Ne.symm hx)).2⟩
        · rintro ⟨hx, hxL⟩; exact ⟨hx, joinT_eq P (Ne.symm hx) hL' hxL⟩
      rw [this, Finset.card_erase_of_mem ((mem_pointsOn P).2 hL'), hLines]; simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hPts] at h1
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ] at h1
    have hpos : 0 < Fintype.card P.Point := Fintype.card_pos_iff.2 ⟨p0⟩
    have : Fintype.card P.Point = (q + 1) * q + 1 := by omega
    rw [this]; ring
  · have h1 : (univ.erase L0).card = ∑ x ∈ pointsOn P L0,
        ((univ.erase L0).filter (fun M => meetT P M L0 = x)).card :=
      Finset.card_eq_sum_card_fiberwise (fun M hM =>
        (mem_pointsOn P).2 (meetT_spec P (Finset.ne_of_mem_erase hM)).2)
    have h2 : ∀ x ∈ pointsOn P L0,
        ((univ.erase L0).filter (fun M => meetT P M L0 = x)).card = q := by
      intro x hx
      have hx' := (mem_pointsOn P).1 hx
      have : (univ.erase L0).filter (fun M => meetT P M L0 = x) = (linesThrough P x).erase L0 := by
        ext M
        simp only [mem_filter, mem_erase, mem_univ, and_true, mem_linesThrough]
        constructor
        · rintro ⟨hM, rfl⟩; exact ⟨hM, (meetT_spec P hM).1⟩
        · rintro ⟨hM, hxM⟩; exact ⟨hM, meetT_eq P hM hxM hx'⟩
      rw [this, Finset.card_erase_of_mem ((mem_linesThrough P).2 hx'), hPts]; simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hLines] at h1
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ] at h1
    have hpos : 0 < Fintype.card P.Line := Fintype.card_pos_iff.2 ⟨L0⟩
    have : Fintype.card P.Line = (q + 1) * q + 1 := by omega
    rw [this]; ring


open Classical in
theorem arc_three [Fintype P.Point] {S : Finset P.Point} (hS : IsMArc P 2 S) {L : P.Line}
    {x y z : P.Point} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxL : P.Inc x L) (hyL : P.Inc y L) (hzL : P.Inc z L) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : False := by
  have h1 : ({x, y, z} : Finset P.Point) ⊆ S.filter (fun w => P.Inc w L) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [*]
  have h2 : ({x, y, z} : Finset P.Point).card = 3 := Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have h3 := Finset.card_le_card h1
  have h4 : (S.filter (fun w => P.Inc w L)).card ≤ 2 := hS L
  omega

open Classical in
noncomputable def secL (S : Finset P.Point) (p : P.Point) : Finset P.Line :=
  (S.erase p).image (joinT P p)

open Classical in
theorem mem_secL {S : Finset P.Point} {p : P.Point} {L : P.Line} :
    L ∈ secL P S p ↔ P.Inc p L ∧ ∃ x ∈ S, x ≠ p ∧ P.Inc x L := by
  unfold secL
  simp only [mem_image, mem_erase]
  constructor
  · rintro ⟨x, ⟨hxp, hx⟩, rfl⟩
    exact ⟨(joinT_spec P (Ne.symm hxp)).1, x, hx, hxp, (joinT_spec P (Ne.symm hxp)).2⟩
  · rintro ⟨hp, x, hx, hxp, hxL⟩
    exact ⟨x, ⟨hxp, hx⟩, joinT_eq P (Ne.symm hxp) hp hxL⟩

open Classical in
theorem card_secL [Fintype P.Point] {S : Finset P.Point} (hS : IsMArc P 2 S) {p : P.Point}
    (hp : p ∈ S) : (secL P S p).card = S.card - 1 := by
  unfold secL
  rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hp]
  intro x hx y hy hxy
  simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at hx hy
  by_contra hne
  have e1 := (joinT_spec P (Ne.symm hx.2)).2
  have e2 := (joinT_spec P (Ne.symm hy.2)).2
  have e0 := (joinT_spec P (Ne.symm hx.2)).1
  rw [← hxy] at e2
  exact arc_three P hS hp hx.1 hy.1 e0 e1 e2 (Ne.symm hx.2) (Ne.symm hy.2) hne

theorem secL_sub [Fintype P.Line] (S : Finset P.Point) (p : P.Point) :
    secL P S p ⊆ linesThrough P p := by
  intro L hL
  exact (mem_linesThrough P).2 ((mem_secL P).1 hL).1

open Classical in
theorem sum_lines [Fintype P.Point] [Fintype P.Line] {S : Finset P.Point} {x : P.Point}
    (hx : x ∉ S) :
    S.card = ∑ L ∈ linesThrough P x, (S.filter (fun y => P.Inc y L)).card := by
  have hne : ∀ s ∈ S, x ≠ s := fun s hs e => hx (e ▸ hs)
  rw [Finset.card_eq_sum_card_fiberwise (f := joinT P x) (t := linesThrough P x)
    (fun s hs => (mem_linesThrough P).2 (joinT_spec P (hne s hs)).1)]
  refine Finset.sum_congr rfl (fun L hL => ?_)
  have hL' := (mem_linesThrough P).1 hL
  congr 1
  ext s
  simp only [mem_filter]
  constructor
  · rintro ⟨hs, rfl⟩; exact ⟨hs, (joinT_spec P (hne s hs)).2⟩
  · rintro ⟨hs, hsL⟩; exact ⟨hs, joinT_eq P (hne s hs) hL' hsL⟩

open Classical in
theorem even_of_no_tangent [Fintype P.Point] [Fintype P.Line] {S : Finset P.Point}
    (hS : IsMArc P 2 S) {x : P.Point} (hx : x ∉ S)
    (h : ∀ L, P.Inc x L → (S.filter (fun y => P.Inc y L)).card ≠ 1) : Even S.card := by
  rw [sum_lines P hx]
  apply Finset.even_sum
  intro L hL
  have h1 := h L ((mem_linesThrough P).1 hL)
  have h2 : (S.filter (fun y => P.Inc y L)).card ≤ 2 := hS L
  rcases (by omega : (S.filter (fun y => P.Inc y L)).card = 0 ∨
      (S.filter (fun y => P.Inc y L)).card = 2) with h3 | h3 <;> rw [h3] <;> decide

open Classical in
theorem bose [Fintype P.Point] [Fintype P.Line] (q : ℕ) (hq : HasOrder P q)
    {S : Finset P.Point} (hS : IsMArc P 2 S) : S.card ≤ q + 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  · have h1 := card_secL P hS hp
    have h2 := Finset.card_le_card (secL_sub P S p)
    rw [(part1_gen P q hq).2.1 p] at h2
    omega

open Classical in
theorem filter_one {S : Finset P.Point} {p : P.Point} {L : P.Line} (hp : p ∈ S)
    (hpL : P.Inc p L) : (S.filter (fun y => P.Inc y L)).card = 1 ↔
      ∀ y ∈ S, P.Inc y L → y = p := by
  constructor
  · intro h y hy hyL
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    have e1 : y ∈ S.filter (fun y => P.Inc y L) := mem_filter.2 ⟨hy, hyL⟩
    have e2 : p ∈ S.filter (fun y => P.Inc y L) := mem_filter.2 ⟨hp, hpL⟩
    rw [ha, mem_singleton] at e1 e2
    rw [e1, e2]
  · intro h
    rw [Finset.card_eq_one]
    refine ⟨p, ?_⟩
    ext y
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hy, hyL⟩; exact h y hy hyL
    · rintro rfl; exact ⟨hp, hpL⟩

open Classical in
theorem bose_odd [Fintype P.Point] [Fintype P.Line] (q : ℕ) (hq : HasOrder P q)
    {S : Finset P.Point} (hS : IsMArc P 2 S) (hodd : q % 2 = 1) : S.card ≤ q + 1 := by
  have hb := bose P q hq hS
  by_contra hc
  have hcard : S.card = q + 2 := by omega
  have p1 := part1_gen P q hq
  have hall : ∀ p ∈ S, secL P S p = linesThrough P p := by
    intro p hp
    apply Finset.eq_of_subset_of_card_le (secL_sub P S p)
    rw [p1.2.1 p, card_secL P hS hp]; omega
  have hlt : S.card < (univ : Finset P.Point).card := by
    rw [Finset.card_univ, p1.2.2.1, hcard]; nlinarith [hq.1]
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hev := even_of_no_tangent P hS hx (by
    intro L hxL h1
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
    have hpS : p ∈ S.filter (fun y => P.Inc y L) := by rw [hp]; exact mem_singleton_self p
    rw [mem_filter] at hpS
    have hL : L ∈ secL P S p := by rw [hall p hpS.1]; exact (mem_linesThrough P).2 hpS.2
    obtain ⟨-, y, hy, hyp, hyL⟩ := (mem_secL P).1 hL
    have : y ∈ S.filter (fun y => P.Inc y L) := mem_filter.2 ⟨hy, hyL⟩
    rw [hp, mem_singleton] at this
    exact hyp this)
  rw [hcard, Nat.even_iff] at hev
  omega


open Classical in
theorem tangent_exists [Fintype P.Point] [Fintype P.Line] (q : ℕ) (hq : HasOrder P q)
    {S : Finset P.Point} (hS : IsMArc P 2 S) (hcard : S.card = q + 1) {p : P.Point}
    (hp : p ∈ S) : ∃! L : P.Line, P.Inc p L ∧ ∀ y ∈ S, P.Inc y L → y = p := by
  have p1 := part1_gen P q hq
  have hc : (linesThrough P p \ secL P S p).card = 1 := by
    rw [Finset.card_sdiff_of_subset (secL_sub P S p), p1.2.1 p, card_secL P hS hp, hcard]; simp
  obtain ⟨L, hL⟩ := Finset.card_eq_one.1 hc
  have key : ∀ M : P.Line, (P.Inc p M ∧ ∀ y ∈ S, P.Inc y M → y = p) ↔
      M ∈ linesThrough P p \ secL P S p := by
    intro M
    rw [mem_sdiff, mem_linesThrough, mem_secL]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro ⟨-, y, hy, hyp, hyM⟩
      exact hyp (h2 y hy hyM)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun y hy hyM => ?_⟩
      by_contra hyp
      exact h2 ⟨h1, y, hy, hyp, hyM⟩
  refine ⟨L, (key L).2 (by rw [hL]; exact mem_singleton_self L), fun M hM => ?_⟩
  have := (key M).1 hM
  rw [hL, mem_singleton] at this
  exact this

open Classical in
theorem qvist [Fintype P.Point] [Fintype P.Line] (q : ℕ) (hq : HasOrder P q)
    {S : Finset P.Point} (hS : IsMArc P 2 S) (heven : q % 2 = 0) (hcard : S.card = q + 1) :
    ∃! N : P.Point, N ∉ S ∧
      (∀ p ∈ S, ∀ L : P.Line, IsTangentAt P S p L → P.Inc N L) ∧
      IsMArc P 2 (insert N S) := by
  have p1 := part1_gen P q hq
  have hq2 := hq.1
  have := nonempty_line P
  have hex : ∀ p, p ∈ S → ∃ L : P.Line, P.Inc p L ∧ ∀ y ∈ S, P.Inc y L → y = p :=
    fun p hp => (tangent_exists P q hq hS hcard hp).exists
  choose! tan htan using hex
  have tan_uniq : ∀ p ∈ S, ∀ L : P.Line, P.Inc p L → (∀ y ∈ S, P.Inc y L → y = p) →
      L = tan p := fun p hp L h1 h2 =>
    (tangent_exists P q hq hS hcard hp).unique ⟨h1, h2⟩ (htan p hp)
  -- every point off S lies on a tangent
  have Q2 : ∀ x, x ∉ S → ∃ p ∈ S, P.Inc x (tan p) := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hev := even_of_no_tangent P hS hx (by
      intro L hxL h1
      obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
      have hpS : p ∈ S.filter (fun y => P.Inc y L) := by rw [hp]; exact mem_singleton_self p
      rw [mem_filter] at hpS
      have := (filter_one P hpS.1 hpS.2).1 h1
      rw [tan_uniq p hpS.1 L hpS.2 this] at hxL
      exact hcon p hpS.1 hxL)
    rw [hcard, Nat.even_iff] at hev
    omega
  -- points off S on a secant lie on a unique tangent
  have Q3 : ∀ s1 ∈ S, ∀ s2 ∈ S, s1 ≠ s2 → ∀ M : P.Line, P.Inc s1 M → P.Inc s2 M →
      ∀ x, P.Inc x M → x ∉ S → ∀ s ∈ S, ∀ s' ∈ S, P.Inc x (tan s) → P.Inc x (tan s') →
      s = s' := by
    intro s1 hs1 s2 hs2 h12 M hM1 hM2
    have tneM : ∀ s ∈ (S.erase s1).erase s2, tan s ≠ M := by
      intro s hs e
      simp only [mem_erase] at hs
      have := (htan s hs.2.2).2 s1 hs1 (e ▸ hM1)
      exact hs.2.1 this.symm
    let g : ∀ s ∈ (S.erase s1).erase s2, P.Point := fun s hs => meetT P (tan s) M
    have hg : ∀ s hs, g s hs ∈ (pointsOn P M).filter (fun y => y ∉ S) := by
      intro s hs
      show meetT P (tan s) M ∈ _
      have hm := meetT_spec P (tneM s hs)
      simp only [mem_erase] at hs
      refine mem_filter.2 ⟨(mem_pointsOn P).2 hm.2, fun hin => ?_⟩
      have e1 := (htan s hs.2.2).2 _ hin hm.1
      rw [e1] at hm
      by_cases a1 : s = s1
      · exact hs.2.1 a1
      · exact arc_three P hS hs.2.2 hs1 hs2 hm.2 hM1 hM2 a1 hs.1 h12
    have notan : ∀ y, P.Inc y M → y ∉ S → ∀ p ∈ S, P.Inc y (tan p) → p ≠ s1 ∧ p ≠ s2 := by
      intro y hyM hyS p hp hy
      constructor
      · rintro rfl
        have hne : y ≠ p := fun e => hyS (e ▸ hp)
        have := line_eq P hne hy (htan p hp).1 hyM hM1
        exact h12 ((htan p hp).2 s2 hs2 (this ▸ hM2)).symm
      · rintro rfl
        have hne : y ≠ p := fun e => hyS (e ▸ hp)
        have := line_eq P hne hy (htan p hp).1 hyM hM2
        exact h12 ((htan p hp).2 s1 hs1 (this ▸ hM1))
    have hsurj : ∀ y ∈ (pointsOn P M).filter (fun y => y ∉ S),
        ∃ s, ∃ (hs : s ∈ (S.erase s1).erase s2), g s hs = y := by
      intro y hy
      rw [mem_filter, mem_pointsOn] at hy
      obtain ⟨p, hp, hyp⟩ := Q2 y hy.2
      have hn := notan y hy.1 hy.2 p hp hyp
      have hmem : p ∈ (S.erase s1).erase s2 := by simp [hp, hn.1, hn.2]
      exact ⟨p, hmem, meetT_eq P (tneM p hmem) hyp hy.1⟩
    have hle : ((S.erase s1).erase s2).card ≤ ((pointsOn P M).filter (fun y => y ∉ S)).card := by
      have hsub : ((pointsOn P M).erase s1).erase s2 ⊆ (pointsOn P M).filter (fun y => y ∉ S) := by
        intro y hy
        simp only [mem_erase, mem_pointsOn] at hy
        refine mem_filter.2 ⟨(mem_pointsOn P).2 hy.2.2, fun hyS => ?_⟩
        exact arc_three P hS hyS hs1 hs2 hy.2.2 hM1 hM2 hy.2.1 hy.1 h12
      refine le_trans ?_ (Finset.card_le_card hsub)
      rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem hs1, Finset.card_erase_of_mem,
        Finset.card_erase_of_mem ((mem_pointsOn P).2 hM1), p1.1 M, hcard]
      · simp [mem_pointsOn, hM2, Ne.symm h12]
      · simp [hs2, Ne.symm h12]
    have hinj := Finset.inj_on_of_surj_on_of_card_le g hg hsurj hle
    intro x hxM hxS s hs s' hs' hx hx'
    have hn := notan x hxM hxS s hs hx
    have hn' := notan x hxM hxS s' hs' hx'
    have m1 : s ∈ (S.erase s1).erase s2 := by simp [hs, hn.1, hn.2]
    have m2 : s' ∈ (S.erase s1).erase s2 := by simp [hs', hn'.1, hn'.2]
    apply hinj m1 m2
    show meetT P (tan s) M = meetT P (tan s') M
    rw [meetT_eq P (tneM s m1) hx hxM, meetT_eq P (tneM s' m2) hx' hxM]
  -- choose two points of S
  have h1lt : 1 < S.card := by omega
  obtain ⟨s1, hs1, s2, hs2, h12⟩ := Finset.one_lt_card.1 h1lt
  have hT : tan s1 ≠ tan s2 := by
    intro e
    have := (htan s1 hs1).2 s2 hs2 (e ▸ (htan s2 hs2).1)
    exact h12 this.symm
  have hN := meetT_spec P hT
  set N := meetT P (tan s1) (tan s2) with hNdef
  have hNS : N ∉ S := by
    intro hin
    have e1 := (htan s1 hs1).2 N hin hN.1
    have e2 := (htan s2 hs2).2 N hin hN.2
    exact h12 (e1.symm.trans e2)
  have hle1 : ∀ L : P.Line, P.Inc N L → ∀ a ∈ S, ∀ b ∈ S, P.Inc a L → P.Inc b L → a = b := by
    intro L hNL a ha b hb haL hbL
    by_contra hab
    exact h12 (Q3 a ha b hb hab L haL hbL N hNL hNS s1 hs1 s2 hs2 hN.1 hN.2)
  have hNtan : ∀ p ∈ S, P.Inc N (tan p) := by
    intro p hp
    have hne : N ≠ p := fun e => hNS (e ▸ hp)
    have hj := joinT_spec P hne
    have := tan_uniq p hp (joinT P N p) hj.2 (fun y hy hyL => hle1 _ hj.1 y hy p hp hyL hj.2)
    rw [← this]; exact hj.1
  have tang_iff : ∀ p ∈ S, ∀ L : P.Line, IsTangentAt P S p L → L = tan p := by
    intro p hp L hL
    obtain ⟨-, hpL, hc⟩ := hL
    exact tan_uniq p hp L hpL ((filter_one P hp hpL).1 hc)
  refine ⟨N, ⟨hNS, fun p hp L hL => (tang_iff p hp L hL) ▸ hNtan p hp, ?_⟩, ?_⟩
  · intro L
    rw [Finset.filter_insert]
    by_cases hNL : P.Inc N L
    · rw [if_pos hNL]
      refine le_trans (Finset.card_insert_le _ _) ?_
      have : (S.filter (fun y => P.Inc y L)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [mem_filter] at ha hb
        exact hle1 L hNL a ha.1 b hb.1 ha.2 hb.2
      omega
    · rw [if_neg hNL]; exact hS L
  · rintro N' ⟨-, hN', -⟩
    have t1 : IsTangentAt P S s1 (tan s1) :=
      ⟨hs1, (htan s1 hs1).1, (filter_one P hs1 (htan s1 hs1).1).2 (htan s1 hs1).2⟩
    have t2 : IsTangentAt P S s2 (tan s2) :=
      ⟨hs2, (htan s2 hs2).1, (filter_one P hs2 (htan s2 hs2).1).2 (htan s2 hs2).2⟩
    exact point_eq P hT (hN' s1 hs1 _ t1) (hN' s2 hs2 _ t2) hN.1 hN.2


open Classical in
theorem buek [Fintype P.Point] {S : Finset P.Point} (hS : IsMArc P 2 S) {p : P.Point}
    (hp : p ∉ S) : ∃ σ : P.Point → P.Point,
      (∀ x ∈ S, σ x ∈ S) ∧
      (∀ x ∈ S, σ (σ x) = x) ∧
      (∀ x ∈ S, IsCollinear3 P p x (σ x)) ∧
      (∀ x ∈ S, σ x = x ↔ ∃ L : P.Line, P.Inc p L ∧ IsTangentAt P S x L) := by
  have hne : ∀ x ∈ S, p ≠ x := fun x hx e => hp (e ▸ hx)
  let σ : P.Point → P.Point := fun x =>
    if h : ∃ y ∈ S, y ≠ x ∧ P.Inc y (joinT P p x) then h.choose else x
  have spec1 : ∀ x, (h : ∃ y ∈ S, y ≠ x ∧ P.Inc y (joinT P p x)) →
      σ x ∈ S ∧ σ x ≠ x ∧ P.Inc (σ x) (joinT P p x) := by
    intro x h
    have e : σ x = h.choose := dif_pos h
    rw [e]; exact h.choose_spec
  have spec2 : ∀ x, ¬ (∃ y ∈ S, y ≠ x ∧ P.Inc y (joinT P p x)) → σ x = x :=
    fun x h => dif_neg h
  have inS : ∀ x ∈ S, σ x ∈ S := by
    intro x hx
    by_cases h : ∃ y ∈ S, y ≠ x ∧ P.Inc y (joinT P p x)
    · exact (spec1 x h).1
    · rw [spec2 x h]; exact hx
  have onL : ∀ x ∈ S, P.Inc (σ x) (joinT P p x) := by
    intro x hx
    by_cases h : ∃ y ∈ S, y ≠ x ∧ P.Inc y (joinT P p x)
    · exact (spec1 x h).2.2
    · rw [spec2 x h]; exact (joinT_spec P (hne x hx)).2
  refine ⟨σ, inS, ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : ∃ y ∈ S, y ≠ x ∧ P.Inc y (joinT P p x)
    · obtain ⟨hyS, hyx, hyL⟩ := spec1 x h
      have hJ : joinT P p (σ x) = joinT P p x :=
        joinT_eq P (hne _ hyS) (joinT_spec P (hne x hx)).1 hyL
      have h' : ∃ y ∈ S, y ≠ σ x ∧ P.Inc y (joinT P p (σ x)) :=
        ⟨x, hx, Ne.symm hyx, by rw [hJ]; exact (joinT_spec P (hne x hx)).2⟩
      obtain ⟨hzS, hzy, hzL⟩ := spec1 _ h'
      rw [hJ] at hzL
      by_contra hzx
      exact arc_three P hS hzS hyS hx hzL hyL (joinT_spec P (hne x hx)).2 hzy hzx hyx
    · rw [spec2 x h, spec2 x h]
  · intro x hx
    exact ⟨joinT P p x, (joinT_spec P (hne x hx)).1, (joinT_spec P (hne x hx)).2, onL x hx⟩
  · intro x hx
    constructor
    · intro hfix
      have h : ¬ ∃ y ∈ S, y ≠ x ∧ P.Inc y (joinT P p x) := by
        intro h; exact (spec1 x h).2.1 hfix
      refine ⟨joinT P p x, (joinT_spec P (hne x hx)).1, hx, (joinT_spec P (hne x hx)).2, ?_⟩
      refine (filter_one P hx (joinT_spec P (hne x hx)).2).2 (fun y hy hyL => ?_)
      by_contra hyx
      exact h ⟨y, hy, hyx, hyL⟩
    · rintro ⟨L, hpL, -, hxL, hc⟩
      have hJ := joinT_eq P (hne x hx) hpL hxL
      apply spec2
      rintro ⟨y, hy, hyx, hyL⟩
      rw [hJ] at hyL
      exact hyx ((filter_one P hx hxL).1 hc y hy hyL)


end Geom


abbrev fanoPlane : AxiomaticProjectivePlane where
  Point := Fin 7
  Line := Fin 7
  Inc p L := p - L = 0 ∨ p - L = 1 ∨ p - L = 3
  join_unique := by unfold ExistsUnique; decide
  meet_unique := by unfold ExistsUnique; decide
  exists_quadrangle := ⟨2, 4, 5, 6, by decide⟩

set_option maxHeartbeats 4000000 in
abbrev pg3Plane : AxiomaticProjectivePlane where
  Point := Fin 13
  Line := Fin 13
  Inc p L := p - L = 0 ∨ p - L = 1 ∨ p - L = 3 ∨ p - L = 9
  join_unique := by unfold ExistsUnique; decide
  meet_unique := by unfold ExistsUnique; decide
  exists_quadrangle := ⟨0, 1, 2, 5, by decide⟩

theorem fano_order : HasOrder fanoPlane 2 := by
  refine ⟨le_rfl, 0, ?_⟩
  have h : (Finset.univ.filter (fun p : Fin 7 => p - 0 = 0 ∨ p - 0 = 1 ∨ p - 0 = 3)).card = 3 := by
    decide
  unfold pointsOn
  convert h

theorem fano_arc : IsMArc fanoPlane 2 ({2, 4, 5, 6} : Finset (Fin 7)) := by
  have h : ∀ L : Fin 7, (({2, 4, 5, 6} : Finset (Fin 7)).filter
      (fun p => p - L = 0 ∨ p - L = 1 ∨ p - L = 3)).card ≤ 2 := by decide
  intro L
  convert h L

theorem pg3_order : HasOrder pg3Plane 3 := by
  refine ⟨by norm_num, 0, ?_⟩
  have h : (Finset.univ.filter (fun p : Fin 13 => p - 0 = 0 ∨ p - 0 = 1 ∨ p - 0 = 3 ∨ p - 0 = 9)).card
      = 4 := by decide
  unfold pointsOn
  convert h

theorem pg3_arc : IsMArc pg3Plane 2 ({0, 1, 2, 5} : Finset (Fin 13)) := by
  have h : ∀ L : Fin 13, (({0, 1, 2, 5} : Finset (Fin 13)).filter
      (fun p => p - L = 0 ∨ p - L = 1 ∨ p - L = 3 ∨ p - L = 9)).card ≤ 2 := by decide
  intro L
  convert h L


section Cubic

theorem medial_assoc (Q : TotallySymmQuasigroup) (e : Q.Carrier) (hm : IsMedial Q)
    (x y z : Q.Carrier) : chAdd Q e (chAdd Q e x y) z = chAdd Q e x (chAdd Q e y z) := by
  unfold chAdd
  congr 1
  calc Q.mul (Q.mul e (Q.mul x y)) z
      = Q.mul (Q.mul e (Q.mul x y)) (Q.mul e (Q.mul e z)) := by
        rw [Q.mul_left_cancel_invol e z]
    _ = Q.mul (Q.mul e e) (Q.mul (Q.mul x y) (Q.mul e z)) := hm _ _ _ _
    _ = Q.mul (Q.mul e e) (Q.mul (Q.mul x e) (Q.mul y z)) := by rw [hm x y e z]
    _ = Q.mul (Q.mul e e) (Q.mul (Q.mul e x) (Q.mul y z)) := by rw [Q.mul_comm x e]
    _ = Q.mul (Q.mul e (Q.mul e x)) (Q.mul e (Q.mul y z)) := (hm _ _ _ _).symm
    _ = Q.mul x (Q.mul e (Q.mul y z)) := by rw [Q.mul_left_cancel_invol e x]

def chGroup (Q : TotallySymmQuasigroup) (e : Q.Carrier)
    (ha : ∀ x y z : Q.Carrier, chAdd Q e (chAdd Q e x y) z = chAdd Q e x (chAdd Q e y z)) :
    AddCommGroup Q.Carrier :=
  letI : Zero Q.Carrier := ⟨e⟩
  letI : Add Q.Carrier := ⟨chAdd Q e⟩
  letI : Neg Q.Carrier := ⟨chNeg Q e⟩
  { add_assoc := ha
    zero_add := fun x => by
      show Q.mul e (Q.mul e x) = x
      exact Q.mul_left_cancel_invol e x
    add_zero := fun x => by
      show Q.mul e (Q.mul x e) = x
      rw [Q.mul_comm x e]; exact Q.mul_left_cancel_invol e x
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun x => by
      show Q.mul e (Q.mul (Q.mul (Q.mul e e) x) x) = e
      rw [Q.mul_comm (Q.mul (Q.mul e e) x) x, Q.mul_comm (Q.mul e e) x,
        Q.mul_left_cancel_invol, Q.mul_left_cancel_invol]
    add_comm := fun x y => by
      show Q.mul e (Q.mul x y) = Q.mul e (Q.mul y x)
      rw [Q.mul_comm x y] }

theorem chGroup_mul (Q : TotallySymmQuasigroup) (e : Q.Carrier)
    (ha : ∀ x y z : Q.Carrier, chAdd Q e (chAdd Q e x y) z = chAdd Q e x (chAdd Q e y z))
    (u v : Q.Carrier) :
    letI := chGroup Q e ha
    Q.mul u v = Q.mul e e + -(u + v) := by
  show Q.mul u v = Q.mul e (Q.mul (Q.mul e e) (Q.mul (Q.mul e e) (Q.mul e (Q.mul u v))))
  rw [Q.mul_left_cancel_invol, Q.mul_left_cancel_invol]

theorem assoc_medial (Q : TotallySymmQuasigroup) (e : Q.Carrier)
    (ha : ∀ x y z : Q.Carrier, chAdd Q e (chAdd Q e x y) z = chAdd Q e x (chAdd Q e y z)) :
    IsMedial Q := by
  let _ := chGroup Q e ha
  have key : ∀ u v : Q.Carrier, Q.mul u v = Q.mul e e + -(u + v) := chGroup_mul Q e ha
  intro a b c d
  generalize hc : Q.mul e e = c0 at key
  simp only [key]
  abel

theorem part3B (Q : TotallySymmQuasigroup) (e : Q.Carrier) :
    (∀ x y : Q.Carrier, chAdd Q e x y = chAdd Q e y x) ∧
      (∀ x : Q.Carrier, chAdd Q e x e = x) ∧
      (∀ x : Q.Carrier, chAdd Q e x (chNeg Q e x) = e) ∧
      ((∀ x y z : Q.Carrier,
          chAdd Q e (chAdd Q e x y) z = chAdd Q e x (chAdd Q e y z)) ↔ IsMedial Q) ∧
      (IsMedial Q →
        (∀ x y : Q.Carrier,
          Q.mul x y = chAdd Q e (Q.mul e e) (chNeg Q e (chAdd Q e x y))) ∧
        (∀ e' : Q.Carrier,
          let φ : Q.Carrier → Q.Carrier := fun x => Q.mul e (Q.mul e' x)
          Function.Bijective φ ∧
          ∀ x y : Q.Carrier, φ (chAdd Q e x y) = chAdd Q e' (φ x) (φ y))) := by
  refine ⟨?_, ?_, ?_, ⟨assoc_medial Q e, fun hm => medial_assoc Q e hm⟩, ?_⟩
  · intro x y; unfold chAdd; rw [Q.mul_comm x y]
  · intro x; unfold chAdd; rw [Q.mul_comm x e, Q.mul_left_cancel_invol]
  · intro x; unfold chAdd chNeg
    rw [Q.mul_comm (Q.mul e e) x, Q.mul_left_cancel_invol, Q.mul_comm e e,
      Q.mul_left_cancel_invol]
  · intro hm
    have ha := medial_assoc Q e hm
    refine ⟨fun x y => ?_, fun e' => ?_⟩
    · unfold chAdd chNeg
      rw [Q.mul_left_cancel_invol, Q.mul_left_cancel_invol]
    · refine ⟨?_, ?_⟩
      · refine Function.bijective_iff_has_inverse.2 ⟨fun y => Q.mul e' (Q.mul e y), ?_, ?_⟩
        · intro x; simp only [Q.mul_left_cancel_invol]
        · intro x; simp only [Q.mul_left_cancel_invol]
      · intro x y
        let _ := chGroup Q e ha
        have key : ∀ u v : Q.Carrier, Q.mul u v = Q.mul e e + -(u + v) := chGroup_mul Q e ha
        unfold chAdd
        generalize hc : Q.mul e e = c0 at key
        simp only [key]
        rw [show e = (0 : Q.Carrier) from rfl]
        abel

end Cubic


theorem part2_all : ∀ (P : AxiomaticProjectivePlane) [Fintype P.Point] [Fintype P.Line] (q : ℕ),
      HasOrder P q →
      ∀ S : Finset P.Point, IsMArc P 2 S →
        S.card ≤ q + 2 ∧
        (q % 2 = 1 → S.card ≤ q + 1) ∧
        (q % 2 = 0 → S.card = q + 1 →
          ∃! N : P.Point, N ∉ S ∧
            (∀ p ∈ S, ∀ L : P.Line, IsTangentAt P S p L → P.Inc N L) ∧
            IsMArc P 2 (by classical exact insert N S)) := by
  intro P _ _ q hq S hS
  exact ⟨bose P q hq hS, bose_odd P q hq hS, fun h1 h2 => qvist P q hq hS h1 h2⟩

end OMA.S_mo_336416

theorem OMA.solution : type_of% @OMA.S_mo_336416.main := by
  refine ⟨fun P _ _ q hq => OMA.S_mo_336416.part1_gen P q hq, OMA.S_mo_336416.part2_all,
    fun P _ _ q _ S hS _ p hp => OMA.S_mo_336416.buek P hS hp, OMA.S_mo_336416.part3B, ?_, ?_⟩
  · exact ⟨OMA.S_mo_336416.fanoPlane, inferInstance, inferInstance,
      OMA.S_mo_336416.fano_order, _, OMA.S_mo_336416.fano_arc, rfl⟩
  · refine ⟨OMA.S_mo_336416.pg3Plane, inferInstance, inferInstance,
      OMA.S_mo_336416.pg3_order, ⟨_, OMA.S_mo_336416.pg3_arc, rfl⟩, fun S hS => ?_⟩
    exact OMA.S_mo_336416.bose_odd _ 3 OMA.S_mo_336416.pg3_order hS rfl
