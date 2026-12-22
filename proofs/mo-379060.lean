import OMAStatements.S_mo_379060
import Mathlib

namespace OMA.S_mo_379060

variable {n : ℕ}

section UpperBound

variable {N M : ℕ}

private theorem score_sum (w : Fin N → Fin N → ℤ) (p : Fin N → Fin N) (i c : Fin N) :
    score w p i c = ∑ j, if j ≠ i ∧ p j = c then
      mass w * w i j - degree w i * degree w j else 0 := by
  unfold score links vol
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j ≠ i ∧ p j = c <;> simp [h]

theorem potential_move {w : Fin N → Fin N → ℤ} (hs : ∀ i j, w i j = w j i)
    (p : Fin N → Fin N) (i c : Fin N) :
    potential w (Function.update p i c) - potential w p =
      2 * (score w p i c - score w p i (p i)) := by
  let E (u v : Fin N) := mass w * w u v - degree w u * degree w v
  have Es (u v) : E u v = E v u := by
    unfold E
    rw [hs u v, mul_comm (degree w u)]
  let d (j : Fin N) := (if j ≠ i ∧ p j = c then E i j else 0) -
    (if j ≠ i ∧ p j = p i then E i j else 0)
  have hd : ∑ j, d j = score w p i c - score w p i (p i) := by
    rw [score_sum, score_sum, ← Finset.sum_sub_distrib]
  let q := Function.update p i c
  have hchg (u v : Fin N) :
      (if q u = q v then E u v else 0) - (if p u = p v then E u v else 0) =
      (if u = i then d v else 0) + (if v = i then d u else 0) := by
    by_cases hu : u = i
    · subst u
      by_cases hv : v = i
      · subst v
        simp [d]
      · simp [d, q, hv, Ne.symm hv, eq_comm]
    · by_cases hv : v = i
      · subst v
        simp [d, q, hu, Es u i]
      · simp [q, hu, hv]
  calc
    _ = ∑ u, ∑ v, ((if u = i then d v else 0) + (if v = i then d u else 0)) := by
      unfold potential
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => hchg u v
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun u v => if u = i then d v else 0)]
      simp [hd, two_mul]

private theorem degree_agg (w : Fin N → Fin N → ℤ) (q : Fin N → Fin M) (a : Fin M) :
    degree (aggregate w q) a = ∑ i, if q i = a then degree w i else 0 := by
  unfold degree aggregate
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  by_cases h : q i = a <;> simp [h]

private theorem mass_agg (w : Fin N → Fin N → ℤ) (q : Fin N → Fin M) :
    mass (aggregate w q) = mass w := by
  unfold mass
  simp_rw [degree_agg]
  rw [Finset.sum_comm]
  simp

private theorem agg_symm {w : Fin N → Fin N → ℤ} (q : Fin N → Fin M)
    (hs : ∀ i j, w i j = w j i) : ∀ a b, aggregate w q a b = aggregate w q b a := by
  intro a b
  unfold aggregate
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [and_comm, hs j i]

private theorem agg_nonneg {w : Fin N → Fin N → ℤ} (q : Fin N → Fin M)
    (hn : ∀ i j, 0 ≤ w i j) : ∀ a b, 0 ≤ aggregate w q a b := by
  intro a b
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split
  · exact hn i j
  · exact le_rfl

theorem potential_aggregate (w : Fin N → Fin N → ℤ) (p : Fin N → Fin N)
    (q : Fin N → Fin M) (h : ∀ i j, p i = p j ↔ q i = q j) :
    potential (aggregate w q) id = potential w p := by
  let E (i j : Fin N) := mass w * w i j - degree w i * degree w j
  have hnode (a : Fin M) :
      mass (aggregate w q) * aggregate w q a a -
      degree (aggregate w q) a * degree (aggregate w q) a =
      ∑ i, ∑ j, if q i = a ∧ q j = a then E i j else 0 := by
    rw [mass_agg, degree_agg]
    unfold aggregate
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : q i = a <;> by_cases hj : q j = a <;> simp [hi, hj, E]
  unfold potential
  simp only [id_eq, Finset.sum_ite_eq, Finset.mem_univ, if_true, hnode]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [h]
  by_cases hij : q i = q j
  · simp [hij, E]
  · rw [if_neg hij]
    exact Finset.sum_eq_zero fun a _ => if_neg fun ha => hij (ha.1.trans ha.2.symm)

private theorem potential_bounds {w : Fin N → Fin N → ℤ} (hn : ∀ i j, 0 ≤ w i j)
    (p : Fin N → Fin N) : -(mass w ^ 2) ≤ potential w p ∧ potential w p ≤ mass w ^ 2 := by
  have hd (i) : 0 ≤ degree w i := Finset.sum_nonneg fun j _ => hn i j
  have hm : 0 ≤ mass w := Finset.sum_nonneg fun i _ => hd i
  constructor
  · calc
      _ = ∑ i, ∑ j, -(degree w i * degree w j) := by
        simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, pow_two, mass]
      _ ≤ _ := by
        unfold potential
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split <;> linarith only [mul_nonneg (hd i) (hd j), mul_nonneg hm (hn i j)]
  · calc
      _ ≤ ∑ i, ∑ j, mass w * w i j := by
        unfold potential
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split <;> linarith only [mul_nonneg (hd i) (hd j), mul_nonneg hm (hn i j)]
      _ = _ := by simp only [← Finset.mul_sum, pow_two, mass, degree]

private theorem run_progress {t : ℕ} {w : Fin N → Fin N → ℤ} {p : Fin N → Fin N}
    (hr : Run w p t) (hs : ∀ i j, w i j = w j i) (hn : ∀ i j, 0 ≤ w i j) :
    2 * (t : ℤ) + potential w p ≤ mass w ^ 2 := by
  induction hr with
  | stop w p => simpa using (potential_bounds hn p).2
  | @move N t w p i c gain _ ih =>
    have hm := potential_move hs p i c
    have h := ih hs hn
    push_cast
    omega
  | @group N M t w p q _ labels _ ih =>
    have h := ih (agg_symm q hs) (agg_nonneg q hn)
    rw [mass_agg, potential_aggregate w p q labels] at h
    exact h

theorem run_bound {t : ℕ} {w : Fin N → Fin N → ℤ} {p : Fin N → Fin N}
    (hs : ∀ i j, w i j = w j i) (hn : ∀ i j, 0 ≤ w i j) (hr : Run w p t) :
    (t : ℤ) ≤ mass w ^ 2 := by
  have ht := run_progress hr hs hn
  have hp := (potential_bounds hn p).1
  omega

end UpperBound


theorem card_Node (n : ℕ) : Fintype.card (Node n) = 137 * n + 3 := by
  simp [Node, Leaf]
  omega

theorem net_symm (n : ℕ) (i j : Node n) : net n i j = net n j i := by
  rcases i with a | b | c <;> rcases j with d | e | f <;> simp [net, or_comm]

theorem net_diag (n : ℕ) (i : Node n) : net n i i = 0 := by
  rcases i with a | b | c <;> simp [net]

theorem net_le (n : ℕ) (i j : Node n) : net n i j ≤ 2 := by
  rcases i with a | b | c <;> rcases j with d | e | f <;> simp [net, attach] <;>
    split_ifs <;> norm_num

theorem visit_inj (n : ℕ) : Function.Injective (visit n) := by
  rintro ((a | b | c) | h | i) ((d | e | f) | g | j) he <;>
    simp only [visit] at he <;> simp <;> omega

theorem quadratic (n : ℕ) :
    Fintype.card (Node n) ^ 2 ≤ 1100 * ((n / 8 + 1) * Fintype.card (Node n)) := by
  rw [sq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by rw [card_Node]; omega)


/-- The weighted row of a path vertex has at most four nonzero terms. -/
theorem path_weighted (i : Fin n) (f : Node n → ℤ) :
    (∑ j, net n (site i) j * f j) =
      (if i.val + 1 < n then 2 * f (hub 0) else 0) + 2 * f (hub 1) +
      (if 0 < i.val then f (site ⟨i.val - 1, by omega⟩) else 0) +
      (if h : i.val + 1 < n then f (site ⟨i.val + 1, h⟩) else 0) := by
  have predSum : (∑ j : Fin n, if j.val + 1 = i.val then f (site j) else 0) =
      (if 0 < i.val then f (site ⟨i.val - 1, by omega⟩) else 0) := by
    split
    · rw [Finset.sum_eq_single_of_mem (⟨i.val - 1, by omega⟩ : Fin n) (Finset.mem_univ _)]
      · exact if_pos (by simp; omega)
      · intro j _ hj
        exact if_neg (by intro h; apply hj; apply Fin.ext; simp only; omega)
    · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
  have succSum : (∑ j : Fin n, if i.val + 1 = j.val then f (site j) else 0) =
      (if h : i.val + 1 < n then f (site ⟨i.val + 1, h⟩) else 0) := by
    split
    · rw [Finset.sum_eq_single_of_mem (⟨i.val + 1, by omega⟩ : Fin n) (Finset.mem_univ _)]
      · exact if_pos rfl
      · intro j _ hj
        exact if_neg (by intro h; apply hj; apply Fin.ext; simp only; omega)
    · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
  have sites : (∑ j : Fin n, net n (site i) (site j) * f (site j)) =
      (if 0 < i.val then f (site ⟨i.val - 1, by omega⟩) else 0) +
      (if h : i.val + 1 < n then f (site ⟨i.val + 1, h⟩) else 0) := by
    rw [← predSum, ← succSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases h : i.val + 1 = j.val
    · have h' : j.val + 1 ≠ i.val := by omega
      simp [net, site, h, h']
    · by_cases h' : j.val + 1 = i.val <;> simp [net, site, h, h']
  rw [Fintype.sum_sum_type]
  conv_lhs => rhs; rw [Fintype.sum_sum_type]
  change (∑ l : Leaf n, net n (site i) (leaf l) * f (leaf l)) +
      ((∑ h : Fin 3, net n (site i) (hub h) * f (hub h)) +
      (∑ j : Fin n, net n (site i) (site j) * f (site j))) = _
  rw [sites, Fin.sum_univ_three]
  simp [leaf, hub, site, net, attach, ite_mul, add_assoc]

theorem path_links (p : Node n → Node n) (i : Fin n) (c : Node n) :
    links (net n) p (site i) c =
      (if p (hub 0) = c ∧ i.val + 1 < n then 2 else 0) +
      (if p (hub 1) = c then 2 else 0) +
      (if _h : 0 < i.val then (if p (site ⟨i.val - 1, by omega⟩) = c then 1 else 0) else 0) +
      (if h : i.val + 1 < n then (if p (site ⟨i.val + 1, h⟩) = c then 1 else 0) else 0) := by
  calc
    _ = ∑ j, net n (site i) j * (if p j = c then 1 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases he : j = site i
      · subst j
        simp [site, net]
      · simp [he, mul_ite]
    _ = _ := by
      rw [path_weighted i (fun j => if p j = c then 1 else 0)]
      by_cases ha : p (hub 0) = c <;> by_cases hi : 0 < i.val <;> simp [ha, hi, mul_ite]

theorem site_deg (hn : 8 ≤ n) (i : Fin n) :
    3 ≤ degree (net n) (site i) ∧ degree (net n) (site i) ≤ 6 := by
  have h := path_weighted i (fun _ => 1)
  simp only [mul_one] at h
  unfold degree
  rw [h]
  split_ifs <;> omega


theorem leaf_deg (l : Leaf n) : degree (net n) (leaf l) = 1 := by
  simp [degree, Fintype.sum_sum_type, leaf, net]

theorem hub_deg (hn : 8 ≤ n) (h : Fin 3) :
    degree (net n) (hub h) =
      if h = 0 then 6 * (n:ℤ) - 2 else if h = 1 then 6 * (n:ℤ) else 128 * (n:ℤ) := by
  have exceptLast : (∑ i : Fin n, if i.val + 1 < n then (2 : ℤ) else 0) = 2 * (n : ℤ) - 2 := by
    cases n with
    | zero => omega
    | succ k =>
      rw [Fin.sum_univ_castSucc]
      simp
      ring
  fin_cases h <;>
    simp [degree, Fintype.sum_sum_type, hub, net, owner, attach, exceptLast] <;> ring

theorem mass_bounds (hn : 8 ≤ n) :
    256 * (n:ℤ) ≤ mass (net n) ∧ mass (net n) ≤ 282 * (n:ℤ) := by
  have low : (∑ _ : Fin n, (3 : ℤ)) ≤ ∑ i : Fin n, degree (net n) (site i) :=
    Finset.sum_le_sum fun i _ => (site_deg hn i).1
  have high : (∑ i : Fin n, degree (net n) (site i)) ≤ ∑ _ : Fin n, (6 : ℤ) :=
    Finset.sum_le_sum fun i _ => (site_deg hn i).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at low high
  have total : mass (net n) = 276 * (n : ℤ) - 2 + ∑ i : Fin n, degree (net n) (site i) := by
    unfold mass
    rw [Fintype.sum_sum_type]
    conv_lhs => rhs; rw [Fintype.sum_sum_type]
    change (∑ l : Leaf n, degree (net n) (leaf l)) +
      ((∑ j : Fin 3, degree (net n) (hub j)) + (∑ i : Fin n, degree (net n) (site i))) = _
    rw [Fin.sum_univ_three]
    simp [leaf_deg, hub_deg hn, Leaf]
    ring
  rw [total]
  omega

theorem net_nonneg (i j : Node n) : 0 ≤ net n i j := by
  rcases i with l | h | a <;> rcases j with r | k | b <;>
    simp [net, attach] <;> split_ifs <;> norm_num

theorem vol_nonneg (_hn : 8 ≤ n) (p : Node n → Node n) (i c : Node n) :
    0 ≤ vol (net n) p i c := by
  refine Finset.sum_nonneg ?_
  intro j _
  split
  · exact Finset.sum_nonneg fun k _ => net_nonneg j k
  · exact le_rfl


theorem leaf_best (hn : 8 ≤ n) (p : Node n → Node n) (hp : ∀ h, p (hub h) = hub h)
    (l : Leaf n) : Best (net n) p (leaf l) (hub (owner l)) := by
  have edge (c : Node n) :
      links (net n) p (leaf l) c = if hub (owner l) = c then 1 else 0 := by
    unfold links
    rw [Fintype.sum_eq_single (hub (owner l))]
    · rw [hp]
      have hd : hub (owner l) ≠ leaf l := by simp [leaf, hub]
      by_cases he : hub (owner l) = c
      · rw [if_pos ⟨hd, he⟩, if_pos he]
        simp [leaf, hub, net]
      · rw [if_neg (fun hc => he hc.2), if_neg he]
    · intro j hj
      rcases j with l' | h | i
      · simp [leaf, net]
      · have hh : owner l ≠ h := fun he => hj (congrArg hub he.symm)
        simp [leaf, net, hh]
      · simp [leaf, net]
  have hv : vol (net n) p (leaf l) (hub (owner l)) < mass (net n) := by
    unfold vol mass
    refine Finset.sum_lt_sum ?_ ⟨leaf l, Finset.mem_univ _, ?_⟩
    · intro j _
      split
      · exact le_rfl
      · exact Finset.sum_nonneg fun i _ => net_nonneg j i
    · simp [leaf_deg]
  have good : 0 < score (net n) p (leaf l) (hub (owner l)) := by
    simpa [score, edge, leaf_deg] using hv
  have poor (c : Node n) (hc : hub (owner l) ≠ c) :
      score (net n) p (leaf l) c ≤ 0 := by
    simpa [score, edge, hc, leaf_deg] using vol_nonneg hn p (leaf l) c
  constructor
  · intro h
    exact ⟨by simp [edge], (poor _ h).trans_lt good⟩
  · intro c _
    by_cases hc : hub (owner l) = c
    · rw [hc]
    · exact (poor c hc).trans good.le

-- Each path vertex can add at most two to a competing community's
-- links and at most six to the volume charged to a hub's own community.
theorem hub_best (hn : 8 ≤ n) (p : Node n → Node n) (hp : Anchored p) (h : Fin 3) :
    Best (net n) p (hub h) (hub h) := by
  let path : Node n → ℤ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))
  have count (c : ℤ) : (∑ j, c * path j) = c * n := by
    simp [path, Fintype.sum_sum_type, mul_comm]
  have hout (c : Node n) (hc : c ≠ hub h) : links (net n) p (hub h) c ≤ 2 * n := by
    rw [← count]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases j with l | a | i
    · by_cases ho : owner l = h
      · have he : p (.inl l) ≠ c := by rw [show p (.inl l) = hub (owner l) from hp.1 l, ho]; exact hc.symm
        simp [he, path]
      · simp [hub, net, path, ho]
    · simp [hub, net, path]
    · simp [hub, net, path, attach]
      split_ifs <;> norm_num
  have hin : degree (net n) (hub h) ≤ links (net n) p (hub h) (hub h) + 2 * n := by
    rw [← count, links, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases j with l | a | i
    · by_cases ho : owner l = h
      · have he : p (.inl l) = hub h := (hp.1 l).trans (congrArg hub ho)
        simp [he, hub, path]
      · simp [hub, net, path, ho]
    · simp [hub, net, path]
    · simp [hub, net, path, attach]
      split_ifs <;> norm_num
  have hv : vol (net n) p (hub h) (hub h) ≤ degree (net n) (hub h) + 6 * n := by
    rw [← count, degree, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases j with l | a | i
    · have he : p (.inl l) = hub (owner l) := hp.1 l
      have hd : degree (net n) (.inl l) = 1 := leaf_deg l
      simp [he, hd, path, hub, net]
    · have he : p (.inr (.inl a)) = hub a := hp.2 a
      simp [he, path, hub, net]
    · have hs : degree (net n) (.inr (.inr i)) ≤ 6 := (site_deg hn i).2
      have h0 : 0 ≤ net n (hub h) (.inr (.inr i)) := net_nonneg _ _
      simp only [path, Sum.elim_inr, mul_one]
      split <;> linarith
  refine ⟨fun he => (he (hp.2 h).symm).elim, ?_⟩
  intro c _
  by_cases hc : c = hub h
  · rw [hc]
  have hd : 5 * (n:ℤ) ≤ degree (net n) (hub h) ∧ degree (net n) (hub h) ≤ 128 * n := by
    rw [hub_deg hn]
    split_ifs <;> omega
  have hd0 : 0 ≤ degree (net n) (hub h) := by omega
  have hm := (mass_bounds hn).1
  have hgap : degree (net n) (hub h) - 4 * n ≤
      links (net n) p (hub h) (hub h) - links (net n) p (hub h) c := by
    linarith only [hin, hout c hc]
  have hprod := mul_le_mul hm hgap (by omega) (by omega)
  have hvol := mul_le_mul_of_nonneg_left
    (show vol (net n) p (hub h) (hub h) - vol (net n) p (hub h) c ≤
      degree (net n) (hub h) + 6 * n by linarith only [hv, vol_nonneg hn p (hub h) c]) hd0
  unfold score
  nlinarith only [hprod, hvol, mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr hd.2),
    mul_le_mul_of_nonneg_left hd.1 (Int.natCast_nonneg n), sq_nonneg (n:ℤ)]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-497814.lean#L715-L723 (via LTS Wiki)
private lemma vol_card_lt (m t : ℕ) (ht : t ≤ m) :
    (Finset.univ.filter (fun r : Fin m => r.val < t)).card = t := by
  have heq : (Finset.univ.filter (fun r : Fin m => r.val < t)).image Fin.val = Finset.range t := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hr
    · intro hx; exact ⟨⟨x, lt_of_lt_of_le hx ht⟩, hx, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]

private def contribution (p : Node n → Node n) (i : Fin n) (h : Fin 3) (j : Fin n) : ℤ :=
  if j ≠ i ∧ p (site j) = hub h then degree (net n) (site j) else 0

/-- A hub accounts for its own degree and its private leaves.
Only the contributions from the path can vary. -/
private theorem vol_parts (p : Node n → Node n) (hp : Anchored p)
    (i : Fin n) (h : Fin 3) (hh : h ≠ 2) :
    vol (net n) p (site i) (hub h) =
      4 * (n : ℤ) + degree (net n) (hub h) + ∑ j, contribution p i h j := by
  have hl : (∑ l : Leaf n, if leaf l ≠ site i ∧ p (leaf l) = hub h then
      degree (net n) (leaf l) else 0) = (4 : ℤ) * n := by
    simp only [hp.1, leaf_deg]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    fin_cases h <;> simp_all [leaf, owner, hub, site]
  have hb : (∑ k : Fin 3, if hub k ≠ site i ∧ p (hub k) = hub h then
      degree (net n) (hub k) else 0) = degree (net n) (hub h) := by
    simp only [hp.2]
    simp [hub, site]
  have hs : (∑ j : Fin n, if site j ≠ site i ∧ p (site j) = hub h then
      degree (net n) (site j) else 0) = ∑ j, contribution p i h j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i <;> simp [contribution, site, hji]
  unfold vol
  rw [Fintype.sum_sum_type]
  conv_lhs =>
    rhs
    rw [Fintype.sum_sum_type]
  exact (congrArg₂ (· + ·) hl (congrArg₂ (· + ·) hb hs)).trans (add_assoc _ _ _).symm

theorem vol_small (hn : 8 ≤ n) (p : Node n → Node n) (hp : Anchored p) (i : Fin n)
    (h : Fin 3) (hh : h ≠ 2) : vol (net n) p (site i) (hub h) ≤ 16 * n := by
  rw [vol_parts p hp i h hh, hub_deg hn]
  have hs : ∑ j, contribution p i h j ≤ ∑ _ : Fin n, (6 : ℤ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    unfold contribution
    split
    · exact (site_deg hn j).2
    · norm_num
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hi : h = 0 ∨ h = 1 := by fin_cases h <;> simp_all
  rcases hi with rfl | rfl <;> norm_num <;> omega

theorem vol_light (hn : 8 ≤ n) (p : Node n → Node n) (hp : Anchored p)
    (i : Fin n) (hs : ∀ j, p (site j) = site j) :
    vol (net n) p (site i) (hub 0) < vol (net n) p (site i) (hub 1) := by
  have he (h : Fin 3) (j : Fin n) : contribution p i h j = 0 := by
    unfold contribution
    rw [hs]
    simp [site, hub]
  rw [vol_parts p hp i 0 (by decide), vol_parts p hp i 1 (by decide),
    hub_deg hn, hub_deg hn]
  norm_num [he]

theorem vol_heavy (hn : 8 ≤ n) (p : Node n → Node n) (hp : Anchored p)
    (i : Fin n) (hs : ∀ j : Fin n, 4 * j.val < 3 * n → p (site j) = hub 0) :
    vol (net n) p (site i) (hub 1) < vol (net n) p (site i) (hub 0) := by
  let k := (3 * n + 3) / 4
  have hk : k ≤ n := by unfold k; omega
  have h01 : (hub 0 : Node n) ≠ hub 1 := by simp [hub]
  have step (j : Fin n) :
      9 * (if j.val < k then (1:ℤ) else 0) - 6 - (if j = i then 3 else 0) ≤
        contribution p i 0 j - contribution p i 1 j := by
    have hd := site_deg hn j
    by_cases hij : j = i
    · simp [contribution, hij]
      split <;> omega
    by_cases hj : j.val < k
    · have h := hs j (by unfold k at hj; omega)
      simp [contribution, hij, hj, h, h01]
      omega
    · simp only [contribution, hij, hj, if_neg, ne_eq, not_false_eq_true, true_and]
      split_ifs <;> omega
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ => step j)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, vol_card_lt n k hk, Finset.sum_sub_distrib] at ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at ht
  rw [vol_parts p hp i 0 (by decide), vol_parts p hp i 1 (by decide),
    hub_deg hn, hub_deg hn]
  norm_num
  unfold k at ht
  omega

/-- Labels at the moment just before visiting i on sweep k+1. -/
def state (k : ℕ) (i j : Node n) : Node n :=
  if visit n j < visit n i then labels n (k+1) j else labels n k j

theorem state_anchored (k : ℕ) (i : Fin n) : Anchored (state k (site i)) := by
  constructor
  · intro l
    have h : visit n (leaf l) < visit n (site i) := by
      rcases l with l | l | l <;> simp only [leaf, site, visit] <;> omega
    rw [state, if_pos h]
    rfl
  · intro h
    have h' : visit n (hub h) < visit n (site i) := by
      simp only [hub, site, visit]
      omega
    rw [state, if_pos h']
    rfl

theorem state_site (k : ℕ) (i j : Fin n) :
    state k (site i) (site j) =
      if j.val < i.val then (if j.val + k + 1 < n then hub 0 else hub 1)
      else if k = 0 then site j else if j.val + k < n then hub 0 else hub 1 := by
  cases k with
  | zero => simp [state, visit, site, labels, hub]
  | succ k =>
    simp only [state, visit, site, labels, hub, add_lt_add_iff_left, Nat.succ_ne_zero, if_false]
    simp only [← add_assoc]

theorem state_links (k : ℕ) (i : Fin n) (c : Node n) :
    links (net n) (state k (site i)) (site i) c =
    (if hub 0 = c ∧ i.val + 1 < n then 2 else 0) +
    (if hub 1 = c then 2 else 0) +
    (if 0 < i.val ∧ (if i.val + k < n then hub 0 else hub 1) = c then 1 else 0) +
    (if h : i.val + 1 < n then
      if (if k = 0 then site ⟨i.val+1,h⟩ else
        if i.val + k + 1 < n then hub 0 else hub 1) = c then 1 else 0
      else 0) := by
  rw [path_links, (state_anchored k i).2, (state_anchored k i).2]
  congr 1
  · congr 1
    by_cases hi : 0 < i.val
    · rw [dif_pos hi, state_site, if_pos (show i.val - 1 < i.val by omega)]
      simp only [hi, true_and, show i.val - 1 + k + 1 = i.val + k by omega]
    · simp [hi]
  · by_cases hi : i.val + 1 < n
    · rw [dif_pos hi, dif_pos hi, state_site, if_neg (show ¬i.val + 1 < i.val by omega)]
      rw [show i.val + 1 + k = i.val + k + 1 by omega]
    · simp [hi]

/-- For a path vertex, even a one-unit link advantage to the chosen
hub dominates the volume penalty. Equal weights are broken by volume. -/
theorem path_choice (hn : 8 ≤ n) (p : Node n → Node n) (hp : Anchored p)
    (i : Fin n) (h : Fin 3) (hh : h ≠ 2)
    (hpos : 0 < links (net n) p (site i) (hub h))
    (hall : ∀ d, d ≠ hub h → links (net n) p (site i) d < links (net n) p (site i) (hub h) ∨
      (links (net n) p (site i) d = links (net n) p (site i) (hub h) ∧
        vol (net n) p (site i) (hub h) < vol (net n) p (site i) d)) :
    Best (net n) p (site i) (hub h) := by
  have beats (d : Node n) (hd : d ≠ hub h) :
      score (net n) p (site i) d < score (net n) p (site i) (hub h) := by
    unfold score
    have deg := site_deg hn i
    have degpos : 0 < degree (net n) (site i) := by omega
    rcases hall d hd with hlt | ⟨heq, hv⟩
    · have hmass := (mass_bounds hn).1
      have hstep : links (net n) p (site i) d + 1 ≤ links (net n) p (site i) (hub h) := by
        omega
      have hmul := mul_le_mul_of_nonneg_left hstep
        (show 0 ≤ mass (net n) by omega)
      have hloss := mul_le_mul deg.2 (vol_small hn p hp i h hh)
        (vol_nonneg hn p (site i) _) (show (0:ℤ) ≤ 6 by decide)
      have hgain := mul_nonneg degpos.le (vol_nonneg hn p (site i) d)
      linarith
    · rw [heq]
      exact sub_lt_sub_left (mul_lt_mul_of_pos_left hv degpos) _
  refine ⟨fun hne => ⟨hpos, beats _ hne.symm⟩, fun d _ => ?_⟩
  rcases eq_or_ne d (hub h) with rfl | hd
  · exact le_rfl
  exact (beats d hd).le

/-- No third community can supply more than one unit of edge weight. -/
theorem other_links (k : ℕ) (i : Fin n) (d : Node n) (ha : d ≠ hub 0) (hb : d ≠ hub 1) :
    links (net n) (state k (site i)) (site i) d ≤ 1 := by
  rw [state_links]
  have hp : (if i.val + k < n then hub 0 else hub 1) ≠ d := by
    split
    · exact ha.symm
    · exact hb.symm
  simp only [ha.symm, hb.symm, hp, false_and, and_false, if_false, zero_add]
  split_ifs <;> omega

theorem a_links (k : ℕ) (i : Fin n) :
    links (net n) (state k (site i)) (site i) (hub 0) =
      (if i.val + 1 < n then 2 else 0) +
      (if 0 < i.val ∧ i.val + k < n then 1 else 0) +
      (if k ≠ 0 ∧ i.val + k + 1 < n then 1 else 0) := by
  rw [state_links]
  have h10 : (hub 1 : Node n) ≠ hub 0 := by simp [hub]
  have hs (j : Fin n) : site j ≠ hub 0 := by simp [site, hub]
  have hp : ((if i.val + k < n then hub 0 else hub 1) = (hub 0 : Node n)) ↔ i.val + k < n := by
    split <;> simp_all
  simp only [hp, h10, true_and, if_false, add_zero]
  congr 1
  by_cases hk : k = 0
  · simp [hk, hs]
  by_cases hi : i.val + 1 < n
  · by_cases h : i.val + k + 1 < n <;> simp [hi, hk, h, h10]
  · have h : ¬ i.val + k + 1 < n := by omega
    simp [hi, h]

theorem b_links (k : ℕ) (i : Fin n) :
    links (net n) (state k (site i)) (site i) (hub 1) =
      2 + (if 0 < i.val ∧ ¬i.val + k < n then 1 else 0) +
      (if i.val + 1 < n ∧ k ≠ 0 ∧ ¬i.val + k + 1 < n then 1 else 0) := by
  rw [state_links]
  have h01 : (hub 0 : Node n) ≠ hub 1 := by simp [hub]
  have hs (j : Fin n) : site j ≠ hub 1 := by simp [site, hub]
  have hp : ((if i.val + k < n then hub 0 else hub 1) = (hub 1 : Node n)) ↔ ¬ i.val + k < n := by
    split <;> simp_all
  simp only [hp, h01, false_and, if_false, if_true, zero_add]
  congr 1
  by_cases hk : k = 0
  · simp [hk, hs]
  by_cases hi : i.val + 1 < n
  · by_cases h : i.val + k + 1 < n <;> simp [hi, hk, h, h01]
  · simp [hi]

/-- Within a sweep, earlier path vertices have updated and later ones
have not. Hence a single new vertex can switch to the second hub, even
though all vertices are scanned. -/
theorem path_best (hn : 8 ≤ n) (k : ℕ) (hk : k ≤ n / 8) (i : Fin n) :
    Best (net n) (state k (site i)) (site i) (labels n (k + 1) (site i)) := by
  have hp := state_anchored k i
  change Best _ _ _ (if i.val + k + 1 < n then hub 0 else hub 1)
  split
  next hi =>
    have hw : 2 ≤ links (net n) (state k (site i)) (site i) (hub 0) := by
      rw [a_links]
      split_ifs <;> omega
    refine path_choice hn _ hp i 0 (by decide) (by omega) ?_
    intro d hd
    by_cases hb : d = hub 1
    · subst d
      rw [b_links, a_links]
      by_cases first : k = 0 ∧ i.val = 0
      · right
        constructor
        · split_ifs <;> omega
        apply vol_light hn _ hp
        intro j
        rw [state_site, if_neg (show ¬j.val < i.val by omega), if_pos first.1]
      · left
        split_ifs <;> omega
    · left
      exact (other_links k i d hd hb).trans_lt (by omega)
  next hi =>
    have hw : 2 ≤ links (net n) (state k (site i)) (site i) (hub 1) := by
      rw [b_links]
      split_ifs <;> omega
    refine path_choice hn _ hp i 1 (by decide) (by omega) ?_
    intro d hd
    by_cases ha : d = hub 0
    · subst d
      rw [a_links, b_links]
      by_cases front : 0 < k ∧ i.val + k < n
      · right
        constructor
        · split_ifs <;> omega
        apply vol_heavy hn _ hp
        intro j hj
        rw [state_site, if_pos (show j.val < i.val by omega),
          if_pos (show j.val + k + 1 < n by omega)]
      · left
        split_ifs <;> omega
    · left
      exact (other_links k i d ha hd).trans_lt (by omega)


/-- By the time a hub is visited its leaves have already joined it. The
moving boundary on the path witnesses a strict change on every sweep. -/
theorem productive (hn : 8 ≤ n) (k : ℕ) (hk : k ≤ n / 8) :
    Sweep (net n) (visit n) (labels n k) (labels n (k + 1)) := by
  have fixed (x : Node n) (h : Fin 3) : state k x (hub h) = hub h := by
    unfold state
    split
    · rfl
    · cases k <;> rfl
  constructor
  · intro he
    let i : Fin n := ⟨n-k-1, by omega⟩
    have hi : i.val + k + 1 = n := by change n - k - 1 + k + 1 = n; omega
    have hnew : labels n (k + 1) (site i) = hub 1 := by
      simp [labels, site, hi]
    have hold : labels n k (site i) ≠ hub 1 := by
      cases k with
      | zero => simp [labels, site, hub]
      | succ j =>
        have hj : i.val + j + 1 < n := by omega
        simp [labels, site, hub, hj]
    exact hold ((congrFun he _).trans hnew)
  · rintro (l | h | i)
    · exact leaf_best hn (state k (leaf l)) (fixed _) l
    · have anchored : Anchored (state (n := n) k (hub h)) := by
        refine ⟨fun l => ?_, fixed _⟩
        have early : visit n (leaf l) < visit n (hub h) := by
          rcases l with a | b | c <;> simp [visit, leaf, hub] <;> omega
        rw [state, if_pos early]
        rfl
      exact hub_best hn _ anchored h
    · exact path_best hn k hk i

end OMA.S_mo_379060

open OMA.S_mo_379060

theorem OMA.solution : type_of% @OMA.S_mo_379060.main := by
  constructor
  · intro N w hs hn
    exact ⟨potential_move hs, fun _ p q h => potential_aggregate w p q h,
      fun _ _ hr => run_bound hs hn hr⟩
  · intro n hn
    exact ⟨card_Node n, net_symm n, net_diag n,
      fun i j => ⟨net_nonneg i j, net_le n i j⟩, mass_bounds hn, visit_inj n,
      funext (fun _ => rfl), productive hn, quadratic n⟩

