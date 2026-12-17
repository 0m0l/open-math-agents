import OMAStatements.S_mo_168327

/-!
# A linear lower bound for the mean total edge length
Credit: @Oceanswave

Take the origin and N points (t, 1/2+t²), with distinct parameters from
[0,1/2]. Each tangent to the parabola separates the origin from every
other point on the arc. A spoke from the origin therefore meets no base
chord except at a common endpoint. The spokes have distinct directions.
Toggling any one of them pairs the graphs containing it with the graphs
omitting it. Each contributes at least 1/4 to the mean.
-/

namespace ParabolicFan
open OMA.S_mo_168327 Set
noncomputable section

private def P (t : ℝ) : Point := !₂[t, 1/2+t^2]
private def S (t : ℝ) := segment ℝ 0 (P t)
@[simp] private lemma first (t : ℝ) : P t 0 = t := rfl
@[simp] private lemma second (t : ℝ) : P t 1 = 1/2+t^2 := rfl

private lemma nonzero (t : ℝ) : P t ≠ 0 := by
  intro h
  have H := congrArg (fun v : Point => v 1) h
  change 1/2+t^2 = 0 at H
  nlinarith [sq_nonneg t]

private lemma on_spoke {p : Point} {t : ℝ} (h : p ∈ S t) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ p = a • P t := by
  obtain ⟨u,a,hu,ha,hs,he⟩ := h
  exact ⟨a,ha,by linarith,by simpa using he.symm⟩

private lemma spoke_meet {p : Point} {t u : ℝ} (ht : t ∈ Icc 0 (1/2)) (hu : u ∈ Icc 0 (1/2))
    (hne : t ≠ u) (hp : p ∈ S t) (hq : p ∈ S u) : p=0 := by
  obtain ⟨a,_,_,ha⟩ := on_spoke hp
  obtain ⟨b,_,_,hb⟩ := on_spoke hq
  have E := ha.symm.trans hb
  have e₁ := congrArg (fun v : Point => v 0) E
  have e₂ := congrArg (fun v : Point => v 1) E
  change a*t=b*u at e₁
  change a*(1/2+t^2)=b*(1/2+u^2) at e₂
  have H : a*(t-u)*(1/2-t*u)=0 := by linear_combination (1/2+u^2)*e₁-u*e₂
  have bound := mul_le_mul ht.2 hu.2 hu.1 (by norm_num)
  have hpos : 0 < 1/2-t*u := by linarith
  have az : a=0 := (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hpos.ne')).resolve_right (sub_ne_zero.mpr hne)
  simp [ha,az]

private def support (t : ℝ) (p : Point) : ℝ := p 1 - 2*t*p 0

private lemma chord_meet {p : Point} {t u v : ℝ} (ht : t ∈ Icc 0 (1/2))
    (hp : p ∈ S t) (hq : p ∈ segment ℝ (P u) (P v)) :
    p=P t ∧ (p=P u ∨ p=P v) := by
  obtain ⟨a,_,ha,ep⟩ := on_spoke hp
  obtain ⟨b,c,hb,hc,hs,eq⟩ := hq
  have sp : support t p = a*(1/2-t^2) := by
    rw [ep]
    change a*(1/2+t^2) - 2*t*(a*t) = _
    ring
  have ch : support t p = (1/2-t^2)+b*(u-t)^2+c*(v-t)^2 := by
    rw [← eq]
    change (b*(1/2+u^2)+c*(1/2+v^2))-2*t*(b*u+c*v) = _
    linear_combination (1/2-t^2)*hs
  have hpos : 0 < 1/2-t^2 := by nlinarith [mul_le_mul ht.2 ht.2 ht.1 (by norm_num)]
  have h₁ : 0 ≤ b*(u-t)^2 := by positivity
  have h₂ : 0 ≤ c*(v-t)^2 := by positivity
  have id : a=1 := by
    by_contra h
    have H := mul_lt_mul_of_pos_right (lt_of_le_of_ne ha h) hpos
    linarith
  have point : p=P t := by simpa [id] using ep
  refine ⟨point,?_⟩
  rw [id,one_mul] at sp
  by_cases pos : b=0
  · have : c=1 := by linarith
    have ht' : v=t := by rw [this] at ch; nlinarith
    exact Or.inr (ht' ▸ point)
  · have z : b*(u-t)^2=0 := by linarith
    have ht' : u=t := by have := (mul_eq_zero.mp z).resolve_left pos; nlinarith
    exact Or.inl (ht' ▸ point)

private def config {N : ℕ} (t : Fin N → ℝ) : Fin (N+1) → Point := Fin.cons 0 (fun i => P (t i))

private lemma meet_ends {N : ℕ} (t : Fin N → ℝ) (ht : ∀ i, t i ∈ Icc 0 (1/2))
    (i : Fin N) (u v : Fin (N+1)) (hn : config t u ≠ config t v)
    (hd : S (t i) ≠ segment ℝ (config t u) (config t v))
    (p : Point) (hp : p ∈ S (t i)) (hq : p ∈ segment ℝ (config t u) (config t v)) :
    (p=0 ∨ p=P (t i)) ∧ (p=config t u ∨ p=config t v) := by
  have origin (j : Fin N) (diff : S (t i) ≠ S (t j)) (mem : p ∈ S (t j)) : p=0 := by
    apply spoke_meet (ht i) (ht j) _ hp mem
    intro e
    exact diff (congrArg S e)
  induction u using Fin.cases with
  | zero =>
    induction v using Fin.cases with
    | zero => exact (hn rfl).elim
    | succ v =>
      have h := origin v hd hq
      exact ⟨Or.inl h,Or.inl h⟩
  | succ u =>
    induction v using Fin.cases with
    | zero =>
      rw [segment_symm] at hd hq
      have h := origin u hd hq
      exact ⟨Or.inl h,Or.inr h⟩
    | succ v =>
      obtain ⟨a,b⟩ := chord_meet (ht i) hp hq
      exact ⟨Or.inr a,b⟩

private lemma available_iff {n : ℕ} (x : Fin n → Point) (s : Set Point) :
    s ∈ availableEdges x ↔ ∃ u v, x u ≠ x v ∧ segment ℝ (x u) (x v) = s := by
  classical
  simp [availableEdges,Finset.mem_image,Prod.exists]

private lemma graph_iff {n : ℕ} (x : Fin n → Point) (G : Finset (Set Point)) :
    G ∈ noncrossingGraphs x ↔ G ⊆ availableEdges x ∧
      ∀ s ∈ G, ∀ t ∈ G, s ≠ t → s ∩ t ⊆ endpoints x s ∩ endpoints x t := by
  classical
  simp [noncrossingGraphs]

private lemma add_spoke {N : ℕ} (t : Fin N → ℝ) (ht : ∀ i, t i ∈ Icc 0 (1/2)) (i : Fin N)
    {G : Finset (Set Point)} (hG : G ∈ noncrossingGraphs (config t)) :
    insert (S (t i)) G ∈ noncrossingGraphs (config t) := by
  classical
  let x := config t
  obtain ⟨sub,good⟩ := (graph_iff x G).mp hG
  have sn : x 0 ≠ x i.succ := (nonzero (t i)).symm
  have eqs : segment ℝ (x 0) (x i.succ) = S (t i) := rfl
  have safe (s : Set Point) (hs : s ∈ G) (hne : S (t i) ≠ s) :
      S (t i) ∩ s ⊆ endpoints x (S (t i)) ∩ endpoints x s := by
    obtain ⟨u,v,hn,rfl⟩ := (available_iff x s).1 (sub hs)
    intro p hp
    obtain ⟨h₁,h₂⟩ := meet_ends t ht i u v hn hne p hp.1 hp.2
    exact ⟨⟨0,i.succ,sn,eqs,h₁⟩,⟨u,v,hn,rfl,h₂⟩⟩
  apply (graph_iff x _).2
  refine ⟨Finset.insert_subset ((available_iff x _).2 ⟨0,i.succ,sn,eqs⟩) sub,?_⟩
  intro s hs z hz hn
  rcases Finset.mem_insert.mp hs with rfl | hs <;> rcases Finset.mem_insert.mp hz with rfl | hz
  · exact (hn rfl).elim
  · exact safe z hz hn
  · simpa only [inter_comm] using safe s hs (Ne.symm hn)
  · exact good s hs z hz hn

private lemma long (t : ℝ) : 1/2 ≤ Metric.diam (S t) := by
  have h := PiLp.norm_apply_le (P t) (1 : Fin 2)
  rw [second,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
  have sb : S t ⊆ Metric.closedBall 0 ‖P t‖ :=
    (convex_closedBall (0:Point) ‖P t‖).segment_subset (by simp) (by simp)
  have hd := Metric.dist_le_diam_of_mem (Metric.isBounded_closedBall.subset sb)
    (left_mem_segment ℝ 0 (P t)) (right_mem_segment ℝ 0 (P t))
  rw [dist_zero_left] at hd
  exact (show 1/2 ≤ ‖P t‖ by nlinarith [sq_nonneg t]).trans hd

private lemma segments_inj {N : ℕ} (t : Fin N → ℝ) (ht : ∀ i, t i ∈ Icc 0 (1/2))
    (inj : Function.Injective t) : Function.Injective (fun i => S (t i)) := by
  intro i j h
  change S (t i) = S (t j) at h
  by_contra n
  have hp : P (t i) ∈ S (t i) := right_mem_segment ℝ _ _
  exact nonzero _ (spoke_meet (ht i) (ht j) (fun e => n (inj e)) hp (by rwa [← h]))

private lemma half_count {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (s : α)
    (add : ∀ G ∈ F, insert s G ∈ F) :
    F.card ≤ 2 * (F.filter (s ∈ ·)).card := by
  classical
  have count : (F.filter (s ∉ ·)).card ≤ (F.filter (s ∈ ·)).card := by
    apply Finset.card_le_card_of_injOn (insert s)
    · intro G hG
      exact Finset.mem_filter.mpr ⟨add G (Finset.mem_filter.mp hG).1,Finset.mem_insert_self _ _⟩
    · intro G hG K hK eqn
      have H := congrArg (fun g : Finset α => g.erase s) eqn
      simpa [(Finset.mem_filter.mp hG).2,(Finset.mem_filter.mp hK).2] using H
  have H := Finset.card_filter_add_card_filter_not (s := F) (fun G : Finset α => s ∈ G)
  omega

private lemma graph_length {N : ℕ} (t : Fin N → ℝ) (ht : ∀ i, t i ∈ Icc 0 (1/2))
    (inj : Function.Injective t) (G : Finset (Set Point)) :
    (∑ i : Fin N, if S (t i) ∈ G then (1/2:ℝ) else 0) ≤ ∑ s ∈ G, Metric.diam s := by
  classical
  let edges := Finset.univ.image (fun i => S (t i))
  calc
    _ = ∑ s ∈ edges, if s ∈ G then (1/2:ℝ) else 0 := by
      unfold edges
      rw [Finset.sum_image (fun i _ j _ h => segments_inj t ht inj h)]
    _ = ∑ s ∈ edges.filter (· ∈ G), (1/2:ℝ) := by rw [Finset.sum_filter]
    _ ≤ ∑ s ∈ edges.filter (· ∈ G), Metric.diam s := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
      exact long _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => (Finset.mem_filter.mp hs).2)
      (fun _ _ _ => Metric.diam_nonneg)

private lemma lower {N : ℕ} (t : Fin N → ℝ) (ht : ∀ i, t i ∈ Icc 0 (1/2)) (inj : Function.Injective t) :
    (N:ℝ)/4 ≤ meanTotalLength (config t) := by
  classical
  let F := noncrossingGraphs (config t)
  have nonempty : F.Nonempty := ⟨∅, (graph_iff _ _).2 (by simp)⟩
  have pos : (0:ℝ)<F.card := by exact_mod_cast Finset.card_pos.mpr nonempty
  change _ ≤ (∑ G ∈ F, ∑ s ∈ G, Metric.diam s)/(F.card:ℝ)
  apply (le_div_iff₀ pos).2
  calc
    _ = ∑ _ : Fin N, (F.card:ℝ)/4 := by simp; ring
    _ ≤ ∑ i : Fin N, ∑ G ∈ F, if S (t i) ∈ G then (1/2:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      have hc := half_count F (S (t i)) (fun _ hG => add_spoke t ht i hG)
      have hcr : (F.card:ℝ) ≤ 2*((F.filter (S (t i) ∈ ·)).card:ℝ) := by exact_mod_cast hc
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul]
      linarith
    _ = _ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun G _ => graph_length t ht inj G)

end
end ParabolicFan

open ParabolicFan OMA.S_mo_168327 Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168327.main) := by
  rintro ⟨C,cap⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (4*C)
  let t := fun i : Fin N => (i.val:ℝ)/(2*((N:ℝ)+1))
  have den : 0 < 2*((N:ℝ)+1) := by positivity
  have ht (i : Fin N) : t i ∈ Icc 0 (1/2) := by
    have h : (i.val:ℝ) < N := by exact_mod_cast i.isLt
    exact ⟨div_nonneg (by positivity) den.le, (div_le_iff₀ den).2 (by linarith)⟩
  have inj : Function.Injective t := by
    intro i j h
    apply Fin.ext
    have H := (div_left_inj' den.ne').mp h
    exact_mod_cast H
  have box (i : Fin (N+1)) (j : Fin 2) : config t i j ∈ Icc (0:ℝ) 1 := by
    induction i using Fin.cases with
    | zero => change (0:ℝ) ∈ Icc 0 1; norm_num
    | succ i =>
      change P (t i) j ∈ Icc 0 1
      fin_cases j
      · exact ⟨(ht i).1, (ht i).2.trans (by norm_num)⟩
      · change 0 ≤ 1/2+(t i)^2 ∧ 1/2+(t i)^2 ≤ 1
        constructor
        · positivity
        · nlinarith [mul_le_mul (ht i).2 (ht i).2 (ht i).1 (by norm_num)]
  linarith [lower t ht inj,cap (N+1) (config t) box]
