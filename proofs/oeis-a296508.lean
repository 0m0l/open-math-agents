import OMAStatements.S_oeis_a296508


namespace OMA.S_oeis_a296508
namespace PrivateProof

theorem tri_step (j : ℕ) : tri (j+1) = tri j + j + 1 := by
  unfold tri
  have h : (j+1)*(j+1+1) = j*(j+1) + 2*(j+1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  omega

theorem tri_mono : Monotone tri := monotone_nat_of_le_succ fun j => by rw [tri_step]; omega

theorem tri_legs (n : ℕ) : tri (legs n) ≤ n := by
  exact Nat.findGreatest_spec (P := fun j => tri j ≤ n) (m := 0) (by simp [tri]) (by simp [tri])

theorem side_strict {n j : ℕ} (hj : 0 < j) (ht : tri j ≤ n) :
    side n (j+1) < side n j := by
  change (if tri (j+1) ≤ n then 1 + (n-tri (j+1))/(j+1) else 0) <
    (if tri j ≤ n then 1 + (n-tri j)/j else 0)
  rw [if_pos ht]
  split_ifs with hn
  · have hmul := Nat.div_mul_le_self (n-tri (j+1)) (j+1)
    have hle : ((n-tri (j+1))/(j+1)+1)*j ≤ n-tri j := by
      rw [tri_step] at *
      rw [Nat.mul_add] at hmul
      rw [Nat.add_mul]
      omega
    have := (Nat.le_div_iff_mul_le hj).2 hle
    omega
  · positivity

theorem side_antitone_on_legs {n i j : ℕ} (hi : 0 < i) (hij : i < j)
    (hj : j ≤ legs n + 1) : side n j < side n i := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hkt : tri k ≤ n := (tri_mono (show k ≤ legs n by omega)).trans (tri_legs n)
    have h := side_strict (n := n) (j := k) (by omega) hkt
    rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with e | e
    · simpa [e] using h
    · exact h.trans (ih e (by omega))

theorem touches_iff (n : ℕ) (h z : ℤ) (s : Finset ℤ) :
    touches n h s z ↔ z ∈ s ∧ width n z.natAbs = h := by
  simp only [touches, layerCell, cornerCell, gridCell, Prod.mk.injEq, width]
  constructor
  · rintro ⟨hm, ha, hb⟩
    exact ⟨hm, by omega⟩
  · rintro ⟨hm, he⟩
    exact ⟨hm, by omega, by omega⟩

theorem side_event (n j : ℕ) (hj : 0 < j) :
    side (n+1) j = side n j + if retained (n+1) j then 1 else 0 := by
  classical
  change (if tri j ≤ n+1 then 1 + (n+1-tri j)/j else 0) =
    (if tri j ≤ n then 1+(n-tri j)/j else 0) +
    (if tri j ≤ n+1 ∧ j ∣ n+1-tri j then 1 else 0)
  by_cases ht : tri j ≤ n
  · have ht' : tri j ≤ n+1 := by omega
    have hs : n+1-tri j = n-tri j+1 := by omega
    simp only [ht, ht', if_true, true_and, hs]
    split_ifs with hd
    · rw [Nat.succ_div_of_dvd hd]
      omega
    · rw [Nat.succ_div_of_not_dvd hd]
      omega
  · by_cases hu : tri j ≤ n+1
    · have he : tri j = n+1 := by omega
      simp [he]
    · simp [ht, hu]

theorem clipped_event (n j q : ℕ) (hj : 0 < j) :
    ((side (n+1) j-q : ℕ) : ℤ) - ((side n j-q : ℕ) : ℤ) =
      if retained (n+1) j ∧ q < side (n+1) j then 1 else 0 := by
  classical
  have := side_event n j hj
  split_ifs at * <;> omega

end PrivateProof
end OMA.S_oeis_a296508

namespace OMA.S_oeis_a296508.PrivateProof

theorem leg_mem {n j : ℕ} (h : j ∈ legList n) : 0 < j ∧ j ≤ legs n := by
  simp only [legList, List.mem_range'_1] at h
  omega

theorem peaks_eq (n : ℕ) :
    peaks n = (oddLegs n).map (fun j => -(side n (j+1) : ℤ)) ++
      ((evenLegs n).map (fun j => (side n j : ℤ))).reverse := by
  unfold peaks boundaryEdges oddLegs evenLegs
  simp only [List.filter_append, List.map_append, List.map_map,
    List.filter_reverse, List.map_reverse, List.filter_map]
  congr 1
  · apply congrArg (List.map _)
    apply List.filter_congr
    intro j hj
    obtain ⟨h1,h2⟩ := leg_mem hj
    have h := side_strict h1 ((tri_mono h2).trans (tri_legs n))
    apply decide_eq_decide.mpr
    change 0 < (if j%2=1 then (side n j : ℤ)-side n (j+1) else (side n (j+1) : ℤ)-side n j) ↔ _
    split_ifs <;> omega
  · apply congrArg List.reverse
    simp only [Function.comp_def, mirrorEdge, leftEdge, neg_neg]
    apply congrArg (List.map _)
    apply List.filter_congr
    intro j hj
    obtain ⟨h1,h2⟩ := leg_mem hj
    have h := side_strict h1 ((tri_mono h2).trans (tri_legs n))
    apply decide_eq_decide.mpr
    split_ifs <;> omega

theorem peaks_pairwise (n : ℕ) : (peaks n).Pairwise (· < ·) := by
  have hs : (legList n).Pairwise (· < ·) := List.pairwise_lt_range' 1
  rw [peaks_eq, List.pairwise_append]
  refine ⟨List.pairwise_map.mpr ?_, List.pairwise_reverse.mpr (List.pairwise_map.mpr ?_), ?_⟩
  · apply (hs.filter _).imp_of_mem
    intro i j hi hj hij
    obtain ⟨_,hj'⟩ := leg_mem (List.mem_filter.mp hj).1
    have := side_antitone_on_legs (n := n) (i := i+1) (j := j+1) (by omega) (by omega) (by omega)
    omega
  · apply (hs.filter _).imp_of_mem
    intro i j hi hj hij
    obtain ⟨hi',_⟩ := leg_mem (List.mem_filter.mp hi).1
    obtain ⟨_,hj'⟩ := leg_mem (List.mem_filter.mp hj).1
    exact_mod_cast side_antitone_on_legs hi' hij (by omega : j ≤ legs n + 1)
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    obtain ⟨h1,h2⟩ := leg_mem (List.mem_filter.mp hj).1
    have := side_strict h1 ((tri_mono h2).trans (tri_legs n))
    omega

end OMA.S_oeis_a296508.PrivateProof
namespace OMA.S_oeis_a296508.PrivateProof

def indicator (n j q : ℕ) : ℤ := if retained n j ∧ q < side n j then 1 else 0

def signed (n j q : ℕ) : ℤ := if j%2=1 then indicator n j q else -indicator n j q

theorem prefix_width (n k q : ℕ) :
    pathX (n+1) k q - pathX n k q =
      (∑ i ∈ Finset.range k, signed (n+1) (i+1) q) -
        (if k%2=1 then indicator (n+1) (k+1) q else 0) := by
  induction k with
  | zero => simp [pathX]
  | succ k ih =>
    have hx (m : ℕ) : pathX m (k+1) q = pathX m k q +
        (if k%2=0 then ((side m (k+1)-q : ℕ) : ℤ)-((side m (k+2)-q : ℕ) : ℤ) else 0) := by
      simp [pathX, Finset.sum_range_succ]
    rw [hx, hx, Finset.sum_range_succ]
    have h1 := clipped_event n (k+1) q (by omega)
    have h2 := clipped_event n (k+2) q (by omega)
    change _ = indicator _ _ _ at h1 h2
    by_cases hk : k%2=0
    · have ha : k%2≠1 := by omega
      have hb : (k+1)%2=1 := by omega
      simp only [signed, hk, ha, hb, if_true, if_false] at ih ⊢
      norm_num at ih ⊢ <;> linarith
    · have ha : k%2=1 := by omega
      have hb : (k+1)%2≠1 := by omega
      simp only [signed, hk, ha, hb, if_true, if_false] at ih ⊢
      norm_num at ih ⊢ <;> linarith

theorem tri_ge (j : ℕ) : j ≤ tri j := by
  induction j with
  | zero => decide
  | succ j ih => rw [tri_step]; omega

theorem side_eq_zero_of_lt {n j : ℕ} (h : n < tri j) : side n j = 0 :=
  if_neg (by omega : ¬tri j ≤ n)

theorem width_signed (n q : ℕ) (hn : 0 < n) :
    width n q = ∑ i ∈ Finset.range n, signed n (i+1) q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have he : indicator (k+1) (k+1+1) q = 0 := by
    simp [indicator, side_eq_zero_of_lt (show k+1 < tri (k+1+1) from
      lt_of_lt_of_le (by omega) (tri_ge _))]
  simpa [width, he] using prefix_width k (k+1) q

end OMA.S_oeis_a296508.PrivateProof
namespace OMA.S_oeis_a296508.PrivateProof

def oddImage (j : ℕ) : ℕ := (j/2) / 2 ^ (j/2).factorization 2

theorem even_encoding {n j : ℕ} (hj : 0 < j) (he : j%2=0) (hr : retained n j) :
    ∃ a b, j = 2*a ∧ n = a*b ∧ b%2=1 ∧ 0 < a := by
  let a := j/2
  have ha : j = 2*a := by dsimp [a]; omega
  obtain ⟨ht,u,hu⟩ := hr
  change n - tri j = j*u at hu
  change tri j ≤ n at ht
  have htri : tri j = a*(2*a+1) := by
    rw [ha]
    unfold tri
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨a, 2*a+1+2*u, ha, ?_, by omega, by omega⟩
  rw [htri,ha] at hu
  rw [htri] at ht
  have hx : n = a*(2*a+1) + (2*a)*u := by omega
  rw [hx]
  ring

theorem odd_image_properties {n j : ℕ} (hj : 0 < j) (he : j%2=0) (hr : retained n j) :
    0 < oddImage j ∧ oddImage j < j ∧ oddImage j % 2 = 1 ∧ retained n (oddImage j) ∧
      j = 2 * (2 ^ n.factorization 2 * oddImage j) := by
  obtain ⟨a,b,ha,hn,hb,ha0⟩ := even_encoding hj he hr
  have hj2 : j/2 = a := by omega
  have hb0 : b ≠ 0 := by omega
  have hfac : n.factorization 2 = a.factorization 2 := by
    rw [hn, Nat.factorization_mul (by omega) hb0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ b), add_zero]
  let d := a / 2 ^ a.factorization 2
  have hid : oddImage j = d := by simp [oddImage, hj2, d]
  have hdecomp : 2 ^ a.factorization 2 * d = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hdvd : d ∣ a := Nat.ordCompl_dvd a 2
  have hmod : ¬2 ∣ d := Nat.not_dvd_ordCompl Nat.prime_two (by omega : a ≠ 0)
  have hdle := Nat.le_of_dvd ha0 hdvd
  have hd0 : 0 < d := by omega
  have hdt : tri d ≤ n := (tri_mono (show d ≤ j by omega)).trans hr.1
  have hdtri : d ∣ tri d := by
    obtain ⟨k,hk⟩ : ∃ k, d+1 = k*2 := ⟨(d+1)/2, by omega⟩
    unfold tri
    rw [hk, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
    exact dvd_mul_right _ _
  have hdn : d ∣ n := hn ▸ dvd_trans hdvd (dvd_mul_right _ _)
  rw [hid, hfac, hdecomp]
  exact ⟨hd0, by omega, by omega, ⟨hdt, Nat.dvd_sub hdn hdtri⟩, ha⟩

def events (n k parity : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter fun j => j%2=parity ∧ retained n j

theorem even_prefix_le_odd (n k : ℕ) :
    (events n k 0).card ≤ (events n k 1).card := by
  apply Finset.card_le_card_of_injOn oddImage
  · intro j hj
    simp only [events, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at *
    obtain ⟨⟨h1,h2⟩,he,hr⟩ := hj
    obtain ⟨hpos,hlt,hm,hret,_⟩ := odd_image_properties h1 he hr
    exact ⟨⟨hpos, by omega⟩, hm, hret⟩
  · intro i hi j hj hij
    simp only [events, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi hj
    have hi' := (odd_image_properties hi.1.1 hi.2.1 hi.2.2).2.2.2.2
    have hj' := (odd_image_properties hj.1.1 hj.2.1 hj.2.2).2.2.2.2
    rw [hij] at hi'
    exact hi'.trans hj'.symm
end OMA.S_oeis_a296508.PrivateProof
namespace OMA.S_oeis_a296508.PrivateProof

theorem event_card_step (n k p : ℕ) :
    (events n (k+1) p).card = (events n k p).card +
      (if (k+1)%2=p ∧ retained n (k+1) then 1 else 0) := by
  classical
  have hset : events n (k+1) p = if (k+1)%2=p ∧ retained n (k+1)
      then insert (k+1) (events n k p) else events n k p := by
    ext x
    split_ifs <;> simp only [events, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert] <;> grind
  rw [hset]
  have hnot : k+1 ∉ events n k p := by simp [events]
  split_ifs <;> simp [hnot]

theorem stack_balance (n k : ℕ) :
    (openLabels n k).length + (events n k 0).card = (events n k 1).card := by
  induction k with
  | zero => simp [openLabels, events]
  | succ k ih =>
    have h := even_prefix_le_odd n (k+1)
    rw [event_card_step, event_card_step] at h ⊢
    simp only [openLabels]
    by_cases hr : retained n (k+1)
    · by_cases he : k%2=0
      · have h1 : (k+1)%2=1 := by omega
        simp only [if_pos hr, hr, true_and, false_and, he, h1, if_true, Nat.one_ne_zero, if_false, List.length_cons] at h ⊢
        omega
      · have h0 : (k+1)%2=0 := by omega
        simp only [if_pos hr, hr, true_and, false_and, he, h0, if_true, Nat.zero_ne_one, if_false, List.length_tail] at h ⊢
        omega
    · simpa [hr]

def cut (n q : ℕ) := Nat.findGreatest (fun j => q < side n j) n

theorem pos_side_iff {n j : ℕ} : 0 < side n j ↔ tri j ≤ n := by
  unfold side
  split_ifs <;> simp_all [tri]

theorem in_legs_of_side_pos {n j : ℕ} (h : 0 < side n j) : j ≤ legs n := by
  have ht := pos_side_iff.mp h
  exact Nat.le_findGreatest ((tri_ge _).trans ht) ht

theorem cut_spec {n q j : ℕ} (hj : 0 < j) : j ≤ cut n q ↔ q < side n j := by
  constructor
  · intro h
    have hq : q < side n (cut n q) := Nat.findGreatest_of_ne_zero (P := fun j => q < side n j) rfl (by omega : cut n q ≠ 0)
    rcases Nat.eq_or_lt_of_le h with he | hl
    · simpa [he] using hq
    have hu := in_legs_of_side_pos (by omega : 0 < side n (cut n q))
    exact hq.trans (side_antitone_on_legs hj hl (by omega))
  · intro h
    have ht := pos_side_iff.mp (show 0 < side n j by omega)
    exact Nat.le_findGreatest ((tri_ge _).trans ht) h

theorem signed_step (n q i : ℕ) (hi : i < cut n q) :
    signed n (i+1) q = ((openLabels n (i+1)).length : ℤ) - (openLabels n i).length := by
  have h := (cut_spec (j := i+1) (by omega)).mp (by omega : i+1 ≤ cut n q)
  have h1 := stack_balance n i
  have h2 := stack_balance n (i+1)
  rw [event_card_step, event_card_step] at h2
  simp only [signed, indicator, h, and_true]
  split_ifs at * <;> omega

theorem width_stack (n q : ℕ) (hn : 0 < n) :
    width n q = ((openLabels n (cut n q)).length : ℤ) := by
  rw [width_signed n q hn]
  have hc : cut n q ≤ n := Nat.findGreatest_le _
  have hs : ∀ k ≤ cut n q, ∑ i ∈ Finset.range k, signed n (i+1) q = ((openLabels n k).length : ℤ) := by
    intro k
    induction k with
    | zero => simp [openLabels]
    | succ k ih =>
      intro h
      rw [Finset.sum_range_succ, ih (by omega), signed_step n q k (by omega)]
      ring
  rw [← hs _ le_rfl]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono hc) _ (fun _ _ => rfl)
  intro i hi
  have h := (Finset.mem_sdiff.mp hi).2
  have hq : ¬q < side n (i+1) := fun e => h (Finset.mem_range.mpr (by
    have := (cut_spec (j := i+1) (by omega)).mpr e
    omega))
  simp [signed, indicator, hq]

end OMA.S_oeis_a296508.PrivateProof
namespace OMA.S_oeis_a296508.PrivateProof

structure Push (n p : ℕ) : Prop where
  pos : 0 < p
  odd : p%2=1
  ret : retained n p

theorem Push.le_n {n p : ℕ} (h : Push n p) : p ≤ n := (tri_ge _).trans h.ret.1

theorem Push.open_eq {n p : ℕ} (h : Push n p) :
    openLabels n p = p :: openLabels n (p-1) := by
  cases p with
  | zero => exact False.elim (by have := h.pos; omega)
  | succ t =>
    have he : t%2=0 := by have := h.odd; omega
    simp only [openLabels, if_pos h.ret, if_pos he, Nat.add_one_sub_one]

theorem open_bound {n t p : ℕ} (hp : p ∈ openLabels n t) : p ≤ t := by
  induction t with
  | zero => simp [openLabels] at hp
  | succ t ih =>
    simp only [openLabels] at hp
    split_ifs at hp
    · rcases List.mem_cons.mp hp with h | h
      · omega
      · exact Nat.le_succ_of_le (ih h)
    · exact Nat.le_succ_of_le (ih (List.mem_of_mem_tail hp))
    · exact Nat.le_succ_of_le (ih hp)

theorem partner_spec {n p : ℕ} (h : Push n p) :
    p < partner n p ∧ (partner n p = n+1 ∨ p ∉ openLabels n (partner n p)) := by
  have hp := h.le_n
  exact Nat.sInf_mem (s := {e : ℕ | p < e ∧ (e=n+1 ∨ p ∉ openLabels n e)})
    ⟨n+1, by exact ⟨by omega, Or.inl rfl⟩⟩

theorem partner_le_of_absent {n p t : ℕ} (hlt : p<t) (hn : p ∉ openLabels n t) :
    partner n p ≤ t :=
  Nat.sInf_le (s := {e : ℕ | p < e ∧ (e=n+1 ∨ p ∉ openLabels n e)}) ⟨hlt, Or.inr hn⟩

theorem partner_le_end {n p : ℕ} (h : Push n p) : partner n p ≤ n+1 :=
  Nat.sInf_le (s := {e : ℕ | p<e ∧ (e=n+1 ∨ p ∉ openLabels n e)}) ⟨by have := h.le_n; omega, Or.inl rfl⟩

theorem stack_before_partner {n p t : ℕ} (h : Push n p) (hpt : p ≤ t) (hte : t < partner n p) :
    ∃ pre : List ℕ, openLabels n t = pre ++ p :: openLabels n (p-1) := by
  induction t, hpt using Nat.le_induction with
  | base => exact ⟨[],h.open_eq⟩
  | succ k hk ih =>
    obtain ⟨pre,he⟩ := ih (by omega)
    have hmem : p ∈ openLabels n (k+1) := by
      by_contra hab
      have := partner_le_of_absent (by omega : p<k+1) hab
      omega
    simp only [openLabels,he] at hmem ⊢
    split_ifs at * with hr ho
    · exact ⟨(k+1)::pre, rfl⟩
    · cases pre with
      | nil =>
        have hb := open_bound (by simpa using hmem : p ∈ openLabels n (p-1))
        have := h.pos
        omega
      | cons x xs => exact ⟨xs,rfl⟩
    · exact ⟨pre,rfl⟩

theorem stack_at_partner {n p : ℕ} (h : Push n p) (he : partner n p ≤ n) :
    retained n (partner n p) ∧ partner n p % 2 = 0 ∧
    openLabels n (partner n p) = openLabels n (p-1) := by
  generalize hh : partner n p = e at *
  obtain ⟨hlt,hend⟩ := partner_spec h
  rw [hh] at hlt hend
  have hgone : p ∉ openLabels n e := hend.resolve_left (by omega)
  cases e with
  | zero => omega
  | succ k =>
    obtain ⟨pre,hpre⟩ := stack_before_partner h (by omega : p ≤ k) (by omega)
    simp only [openLabels, hpre] at hgone ⊢
    split_ifs at hgone ⊢ with hr ho
    · simp at hgone
    · cases pre with
      | nil => exact ⟨hr, by omega, rfl⟩
      | cons x xs => simp at hgone
    · simp at hgone

end OMA.S_oeis_a296508.PrivateProof
namespace OMA.S_oeis_a296508.PrivateProof

theorem cut_inside {n j q : ℕ} (hj : 0 < j) (hlo : side n (j+1) ≤ q) (hhi : q < side n j) :
    cut n q = j := by
  have h1 := (cut_spec hj).mpr hhi
  have h2 : ¬ j+1 ≤ cut n q := fun h => (Nat.not_lt.mpr hlo) ((cut_spec (by omega)).mp h)
  omega

theorem cut_side {n j : ℕ} (hj : 0 < j) (ht : tri j ≤ n) :
    cut n (side n j) = j-1 := by
  have hu : ¬j ≤ cut n (side n j) := fun h => (lt_irrefl _) ((cut_spec hj).mp h)
  cases j with
  | zero => omega
  | succ k =>
    by_cases hz : k=0
    · omega
    have hk := side_strict (Nat.pos_of_ne_zero hz) ((tri_mono (show k ≤ k+1 by omega)).trans ht)
    have hl := (cut_spec (Nat.pos_of_ne_zero hz)).mpr hk
    omega

theorem cut_outer {n j : ℕ} (hj : 0 < j) (ht : tri j ≤ n) :
    cut n (side n j-1) = j := by
  have h := side_strict hj ht
  exact cut_inside hj (by omega) (by omega)

theorem cut_inner {n j : ℕ} (hj : 0 < j) (ht : tri j ≤ n) :
    cut n (side n (j+1)) = j := cut_inside hj le_rfl (side_strict hj ht)

theorem geometricBirths_eq (n : ℕ) : geometricBirths n = labels n := by
  ext j
  simp only [geometricBirths, labels, Finset.mem_filter, Finset.mem_Icc]
  by_cases h : 1 ≤ j ∧ j ≤ n
  · simp only [h, true_and]
    by_cases ht : tri j ≤ n
    · rw [width_stack _ _ (by omega), width_stack _ _ (by omega), cut_side h.1 ht, cut_outer h.1 ht]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      simp only [Nat.add_one_sub_one, openLabels]
      change ((openLabels n k).length : ℤ) < ((if retained n (k+1) then (if k%2=0 then (k+1)::openLabels n k else (openLabels n k).tail) else openLabels n k).length : ℤ) ↔ (k+1)%2=1 ∧ retained n (k+1)
      by_cases hr : retained n (k+1)
      · rw [if_pos hr]
        rw [and_iff_left hr]
        split_ifs <;> simp only [List.length_cons, List.length_tail] <;> omega
      · simp only [if_neg hr, if_false, lt_self_iff_false, and_false, hr]
    · have hs := side_eq_zero_of_lt (Nat.lt_of_not_ge ht)
      have hr : ¬retained n j := fun hr => ht hr.1
      simp [hs, hr]
  · simp [h]

theorem runCells_eq {n p : ℕ} (h : Push n p) :
    runCells n p = Finset.Ico (side n (partner n p)) (side n p) := by
  have hn : 0 < n := lt_of_lt_of_le h.pos h.le_n
  have ht := h.ret.1
  have hw := width_stack n (side n p) hn
  rw [cut_side h.pos ht] at hw
  have he := (partner_spec h).1
  have hne := partner_le_end h
  ext q
  simp only [runCells, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hqp,ha⟩
    refine ⟨?_, hqp⟩
    by_contra hq
    have hq' : q < side n (partner n p) := by omega
    have hte := pos_side_iff.mp (show 0 < side n (partner n p) by omega)
    have hen := (tri_ge _).trans hte
    have hret := (stack_at_partner h hen).2.2
    let z := side n (partner n p)-1
    have hze : cut n z = partner n p := cut_outer (by omega) hte
    have hsp := side_antitone_on_legs (n := n) h.pos he (by
      have := in_legs_of_side_pos (n := n) (j := partner n p) (pos_side_iff.mpr hte)
      omega)
    have hz := ha z ⟨by dsimp [z]; omega, by dsimp [z]; omega⟩
    rw [hw, width_stack _ _ hn, hze, hret] at hz
    omega
  · rintro ⟨hqe,hqp⟩
    refine ⟨hqp, ?_⟩
    intro z hz
    have hl := (cut_spec h.pos).mpr hz.2
    have hu : cut n z < partner n p := by
      by_contra! hu
      have := (cut_spec (show 0 < partner n p by omega)).mp hu
      omega
    obtain ⟨pre,hpre⟩ := stack_before_partner h hl hu
    rw [hw, width_stack _ _ hn, hpre, List.length_append, List.length_cons]
    omega

end OMA.S_oeis_a296508.PrivateProof
namespace OMA.S_oeis_a296508.PrivateProof

def leftPeak (n p : ℕ) : ℤ := -(side n (p+1) : ℤ)
def rightPeak (n j : ℕ) : ℤ := (side n j : ℤ)

theorem leg_mem_iff (n j : ℕ) : j ∈ legList n ↔ 0 < j ∧ j ≤ legs n := by
  simp only [legList, List.mem_range'_1]
  omega

theorem push_in_legs {n p : ℕ} (h : Push n p) : p ≤ legs n :=
  Nat.le_findGreatest h.le_n h.ret.1

theorem left_in_peaks {n p : ℕ} (h : Push n p) : leftPeak n p ∈ peaks n := by
  rw [peaks_eq]
  apply List.mem_append_left
  apply List.mem_map.mpr
  exact ⟨p,List.mem_filter.mpr ⟨(leg_mem_iff _ _).2 ⟨h.pos,push_in_legs h⟩, by simp [h.odd]⟩,rfl⟩

theorem right_in_peaks {n e : ℕ} (hp : 0 < e) (hm : e%2=0) (hr : retained n e) :
    rightPeak n e ∈ peaks n := by
  rw [peaks_eq]
  apply List.mem_append_right
  apply List.mem_reverse.mpr
  apply List.mem_map.mpr
  have hl : e ≤ legs n := Nat.le_findGreatest ((tri_ge _).trans hr.1) hr.1
  exact ⟨e,List.mem_filter.mpr ⟨(leg_mem_iff _ _).2 ⟨hp,hl⟩,by simp [hm]⟩,rfl⟩

theorem first_left_bound {n p : ℕ} (h : Push n p) {z : ℤ} (hz : z ∈ peaks n)
    (hlo : -(side n p : ℤ) < z) : leftPeak n p ≤ z := by
  rw [peaks_eq] at hz
  rcases List.mem_append.mp hz with hz|hz
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hip,hil⟩ := leg_mem (List.mem_filter.mp hi).1
    have hpl := push_in_legs h
    unfold leftPeak
    by_cases he : i=p
    · simp [he]
    by_cases hj : p < i
    · have := side_antitone_on_legs (n := n) (i := p+1) (j := i+1) (by omega) (by omega) (by omega)
      omega
    · by_cases he' : i+1=p
      · rw [he'] at hlo
        omega
      have := side_antitone_on_legs (n := n) (i := i+1) (j := p) (by omega) (by omega) (by omega)
      omega
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    unfold leftPeak
    omega

theorem contribution_of_first {n : ℕ} {z f h : ℤ} {s : Finset ℤ}
    (hz : z ∈ peaks n) (hf : f ∈ peaks n) (ht : touches n h s f)
    (hl : ∀ w ∈ peaks n, touches n h s w → f ≤ w) :
    contribution n (peaks n) z h s = if z=f then s.card else 0 := by
  classical
  by_cases he : z=f
  · subst z
    have hall : ∀ w ∈ peaks n, w < f → ¬ touches n h s w :=
      fun w hw hlt ht' => (not_le_of_gt hlt) (hl w hw ht')
    unfold contribution
    rw [if_pos ⟨ht,hall⟩, if_pos rfl]
  · have hnot : ¬(touches n h s z ∧ ∀ w ∈ peaks n, w < z → ¬ touches n h s w) := by
      rintro ⟨ht',hall⟩
      exact hall f hf (lt_of_le_of_ne (hl z hz ht') (Ne.symm he)) ht
    simp [contribution,he,hnot]

theorem left_width {n p : ℕ} (h : Push n p) :
    width n (leftPeak n p).natAbs = width n (side n p-1) := by
  have hn := lt_of_lt_of_le h.pos h.le_n
  simp only [leftPeak, Int.natAbs_neg, Int.natAbs_natCast, width_stack _ _ hn,
    cut_inner h.pos h.ret.1, cut_outer h.pos h.ret.1]

theorem right_width {n p : ℕ} (h : Push n p) (he : partner n p ≤ n) :
    width n (rightPeak n (partner n p)).natAbs = width n (side n p-1) := by
  have hn := lt_of_lt_of_le h.pos h.le_n
  have hp := (partner_spec h).1
  obtain ⟨hr,hm,hs⟩ := stack_at_partner h he
  simp only [rightPeak, Int.natAbs_natCast, width_stack _ _ hn, cut_outer h.pos h.ret.1,
    cut_side (show 0 < partner n p by omega) hr.1, h.open_eq, List.length_cons]
  have hstep := stack_balance n (partner n p)
  have hprev := stack_balance n (partner n p-1)
  generalize hex : partner n p = e at *
  cases e with
  | zero => omega
  | succ k =>
    simp only [Nat.add_one_sub_one] at *
    rw [event_card_step, event_card_step] at hstep
    rw [hs] at hstep
    simp only [hm, if_pos hr, true_and, Nat.zero_ne_one, false_and, if_false] at hstep
    omega

theorem inner_in_run {n p : ℕ} (h : Push n p) : side n (p+1) ∈ runCells n p := by
  rw [runCells_eq h, Finset.mem_Ico]
  refine ⟨?_,side_strict h.pos h.ret.1⟩
  have he := (partner_spec h).1
  by_cases hz : side n (partner n p)=0
  · omega
  have hl := in_legs_of_side_pos (Nat.pos_of_ne_zero hz)
  by_cases ht : p+1 = partner n p
  · rw [ht]
  have := side_antitone_on_legs (n := n) (i := p+1) (j := partner n p) (by omega) (by omega) (by omega)
  omega

theorem left_charge {n p : ℕ} (h : Push n p) (s : Finset ℤ) (hl : leftPeak n p ∈ s)
    (hb : ∀ w ∈ s, -(side n p : ℤ) < w) {z : ℤ} (hz : z ∈ peaks n) :
    contribution n (peaks n) z (width n (side n p-1)) s =
      if z=leftPeak n p then s.card else 0 :=
  contribution_of_first hz (left_in_peaks h) ((touches_iff ..).2 ⟨hl,left_width h⟩)
    fun w hw ht => first_left_bound h hw (hb w ht.1)

end OMA.S_oeis_a296508.PrivateProof
namespace OMA.S_oeis_a296508.PrivateProof

theorem card_left (s : Finset ℕ) : (leftWing s).card=s.card :=
  Finset.card_image_of_injective _ (fun a b h => by omega)

theorem card_right (s : Finset ℕ) : (rightWing s).card=s.card :=
  Finset.card_image_of_injective _ (fun a b h => by omega)

theorem card_central {s : Finset ℕ} (hz : 0 ∈ s) :
    (leftWing s ∪ rightWing s).card = 2*s.card-1 := by
  have he : leftWing s ∩ rightWing s = {0} := by
    ext z
    simp only [Finset.mem_inter, leftWing, rightWing, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a,_,ha⟩,⟨b,_,hb⟩⟩
      omega
    · rintro rfl
      exact ⟨⟨0,hz,by simp⟩,⟨0,hz,by simp⟩⟩
  have hc := Finset.card_union_add_card_inter (leftWing s) (rightWing s)
  rw [he,Finset.card_singleton,card_left,card_right] at hc
  omega

theorem matched_card {n p : ℕ} (h : Push n p) (he : partner n p ≤ n) :
    (runCells n p).card = pairValue n p (partner n p) := by
  have hr := (stack_at_partner h he).1
  have hpp := pos_side_iff.mpr h.ret.1
  have hep := pos_side_iff.mpr hr.1
  rw [runCells_eq h, Nat.card_Ico]
  unfold pairValue stairs
  rw [if_pos h.ret, if_pos hr]
  omega

theorem unmatched_side {n p : ℕ} (h : Push n p) (he : ¬partner n p ≤ n) :
    side n (partner n p)=0 := by
  apply side_eq_zero_of_lt
  have := tri_ge (partner n p)
  omega

theorem piece_formula {n p : ℕ} (h : Push n p) {z : ℤ} (hz : z ∈ peaks n) :
    pieceCharge n (peaks n) z p =
      (if z=leftPeak n p then (if partner n p ≤ n then pairValue n p (partner n p) else stairs n p) else 0) +
      (if partner n p ≤ n ∧ z=rightPeak n (partner n p) then pairValue n p (partner n p) else 0) := by
  classical
  let s := runCells n p
  have hin : leftPeak n p ∈ leftWing s := Finset.mem_image.mpr ⟨_,inner_in_run h,rfl⟩
  have hlower : ∀ w ∈ leftWing s, -(side n p : ℤ) < w := by
    intro w hw
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
    change q ∈ runCells n p at hq
    rw [runCells_eq h,Finset.mem_Ico] at hq
    omega
  have hrbound : ∀ w ∈ rightWing s, -(side n p : ℤ) < w := by
    intro w hw
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hw
    have := pos_side_iff.mpr h.ret.1
    omega
  change ((pieces s).map _).sum = _
  by_cases he : partner n p ≤ n
  · obtain ⟨hr,hm,_⟩ := stack_at_partner h he
    have hep := (partner_spec h).1
    have hp := pos_side_iff.mpr hr.1
    have hnot : 0 ∉ s := by simp [s,runCells_eq h,Nat.ne_of_gt hp]
    have hright : rightPeak n (partner n p) ∈ rightWing s := by
      apply Finset.mem_image.mpr
      refine ⟨side n (partner n p), ?_,rfl⟩
      rw [show s=runCells n p from rfl,runCells_eq h,Finset.mem_Ico]
      have hl := in_legs_of_side_pos hp
      exact ⟨le_rfl,side_antitone_on_legs h.pos hep (by omega)⟩
    have rh := contribution_of_first hz (right_in_peaks (show 0 < partner n p by omega) hm hr)
      ((touches_iff ..).2 ⟨hright,right_width h he⟩) (by
        intro w _ ht
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht.1
        change q ∈ runCells n p at hq
        rw [runCells_eq h,Finset.mem_Ico] at hq
        unfold rightPeak
        exact_mod_cast hq.1)
    simp only [pieces, if_neg hnot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, left_charge h _ hin hlower hz, rh, card_left, card_right, he, true_and, if_true]
    rw [show s.card = pairValue n p (partner n p) from matched_card h he]
  · have hs := unmatched_side h he
    have hpp := pos_side_iff.mpr h.ret.1
    have hzero : 0 ∈ s := by simp [s,runCells_eq h, hs,hpp]
    have hc : 2*s.card-1 = stairs n p := by simp [s, runCells_eq h,hs,stairs,if_pos h.ret]
    have lc := left_charge h (leftWing s ∪ rightWing s) (Finset.mem_union_left _ hin) (by
      intro w hw
      exact (Finset.mem_union.mp hw).elim (hlower w) (hrbound w)) hz
    simp only [pieces, if_pos hzero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, lc,card_central hzero,hc,he,false_and,if_false]

end OMA.S_oeis_a296508.PrivateProof
namespace OMA.S_oeis_a296508.PrivateProof

theorem open_nodup (n k : ℕ) : (openLabels n k).Nodup := by
  induction k with
  | zero => simp [openLabels]
  | succ k ih =>
    simp only [openLabels]
    split_ifs
    · exact List.nodup_cons.mpr ⟨fun h => by have := open_bound h; omega, ih⟩
    · exact ih.tail
    · exact ih

theorem open_history {n p k : ℕ} (h : p ∈ openLabels n k) :
    Push n p ∧ p ≤ k ∧ ∀ u, p ≤ u → u ≤ k → p ∈ openLabels n u := by
  induction k with
  | zero => simp [openLabels] at h
  | succ k ih =>
    by_cases hp : p=k+1
    · subst p
      have h' := h
      simp only [openLabels] at h'
      split_ifs at h' with hr he
      · exact ⟨⟨by omega, by omega, hr⟩, le_rfl, fun u h1 h2 => (le_antisymm h2 h1) ▸ h⟩
      · have := open_bound (List.mem_of_mem_tail h'); omega
      · have := open_bound h'; omega
    · have h' := h
      simp only [openLabels] at h'
      have hprev : p ∈ openLabels n k := by
        split_ifs at h'
        · exact (List.mem_cons.mp h').resolve_left hp
        · exact List.mem_of_mem_tail h'
        · exact h'
      obtain ⟨hpush,hpk,hu⟩ := ih hprev
      refine ⟨hpush,by omega, fun u h1 h2 => ?_⟩
      by_cases he : u=k+1
      · simpa [he] using h
      · exact hu _ h1 (by omega)

theorem mate_exists {n e : ℕ} (he : 0 < e) (hm : e%2=0) (hr : retained n e) :
    (mates n e).Nonempty := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  have hn : k+1 ≤ n := (tri_ge _).trans hr.1
  have hbal := stack_balance n k
  have hineq := even_prefix_le_odd n (k+1)
  rw [event_card_step, event_card_step] at hineq
  simp only [hm, true_and, Nat.zero_ne_one, false_and, if_false, if_pos hr] at hineq
  have hpos : 0 < (openLabels n k).length := by omega
  cases hs : openLabels n k with
  | nil => rw [hs] at hpos; simp at hpos
  | cons p tail =>
    have hmem : p ∈ openLabels n k := by simp [hs]
    obtain ⟨hpush,hpk,hh⟩ := open_history hmem
    have hnd := open_nodup n k
    rw [hs, List.nodup_cons] at hnd
    have hgone : p ∉ openLabels n (k+1) := by
      simp only [openLabels, if_pos hr, if_neg (by omega : ¬k%2=0), hs, List.tail_cons]
      exact hnd.1
    have hb := partner_le_of_absent (by omega : p<k+1) hgone
    have heq : partner n p = k+1 := by
      obtain ⟨ha,hb'⟩ := partner_spec hpush
      have hnot := hb'.resolve_left (by omega)
      by_contra ht
      exact hnot (hh _ (by omega) (by omega))
    refine ⟨p,Finset.mem_filter.mpr ⟨?_,heq⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpush.pos,hpush.le_n⟩,hpush.odd,hpush.ret⟩

end OMA.S_oeis_a296508.PrivateProof
namespace OMA.S_oeis_a296508.PrivateProof

theorem push_of_label {n p : ℕ} (hp : p ∈ labels n) : Push n p := by
  obtain ⟨hi,ho,hr⟩ := Finset.mem_filter.mp hp
  exact ⟨(Finset.mem_Icc.mp hi).1, ho, hr⟩

theorem leftPeak_inj {n i j : ℕ} (hi : i ≤ legs n) (hj : j ≤ legs n) :
    leftPeak n i = leftPeak n j ↔ i=j := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  unfold leftPeak at h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have := side_antitone_on_legs (n := n) (i := i+1) (j := j+1) (by omega) (by omega) (by omega)
    omega
  · have := side_antitone_on_legs (n := n) (i := j+1) (j := i+1) (by omega) (by omega) (by omega)
    omega

theorem rightPeak_inj {n i j : ℕ} (hip : 0 < i) (hi : i ≤ legs n)
    (hjp : 0 < j) (hj : j ≤ legs n) : rightPeak n i = rightPeak n j ↔ i=j := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  unfold rightPeak at h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have := side_antitone_on_legs (n := n) hip hlt (by omega)
    omega
  · have := side_antitone_on_legs (n := n) hjp hgt (by omega)
    omega

theorem charge_odd {n i : ℕ} (hi : i ∈ oddLegs n) :
    charge n (peaks n) (leftPeak n i) = numEntry n i := by
  classical
  obtain ⟨hleg,hodd⟩ := List.mem_filter.mp hi
  have ho : i%2=1 := of_decide_eq_true hodd
  obtain ⟨hip,hil⟩ := leg_mem hleg
  have hz : leftPeak n i ∈ peaks n := by
    rw [peaks_eq]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  let v := if partner n i ≤ n then pairValue n i (partner n i) else stairs n i
  have hpiece (p) (hp : p ∈ labels n) : pieceCharge n (peaks n) (leftPeak n i) p = if i=p then v else 0 := by
    have h := push_of_label hp
    rw [piece_formula h hz]
    simp only [leftPeak_inj hil (push_in_legs h)]
    have hfalse : ¬ (partner n p ≤ n ∧ leftPeak n i = rightPeak n (partner n p)) := by
      rintro ⟨hm,he⟩
      have hpos := pos_side_iff.mpr (stack_at_partner h hm).1.1
      unfold leftPeak rightPeak at he
      omega
    rw [if_neg hfalse,add_zero]
    by_cases he : i=p <;> simp [he,v]
  unfold charge
  rw [geometricBirths_eq,Finset.sum_congr rfl hpiece]
  classical
  by_cases hr : retained n i
  · have hmem : i ∈ labels n := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hip,
        (tri_ge _).trans hr.1⟩,ho,hr⟩
    simp [numEntry, ho, hmem, v]
    split_ifs <;> tauto
  · have hmem : i ∉ labels n := fun h => hr (push_of_label h).ret
    simp [numEntry, ho, hmem, hr, stairs]

theorem charge_even {n i : ℕ} (hi : i ∈ evenLegs n) :
    charge n (peaks n) (rightPeak n i) = numEntry n i := by
  classical
  obtain ⟨hleg,heven⟩ := List.mem_filter.mp hi
  have hm : i%2=0 := of_decide_eq_true heven
  obtain ⟨hip,hil⟩ := leg_mem hleg
  have htp := (tri_mono hil).trans (tri_legs n)
  have hin := (tri_ge _).trans htp
  have hz : rightPeak n i ∈ peaks n := by
    rw [peaks_eq]
    exact List.mem_append_right _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩))
  have hpiece (p) (hp : p ∈ labels n) :
      pieceCharge n (peaks n) (rightPeak n i) p =
        if partner n p=i then pairValue n p i else 0 := by
    have h := push_of_label hp
    rw [piece_formula h hz]
    have hpos := pos_side_iff.mpr htp
    have hf : rightPeak n i ≠ leftPeak n p := by unfold rightPeak leftPeak; omega
    rw [if_neg hf,zero_add]
    by_cases he : partner n p ≤ n
    · have hl := in_legs_of_side_pos (pos_side_iff.mpr (stack_at_partner h he).1.1)
      have hpp := (partner_spec h).1
      simp only [he,true_and,rightPeak_inj hip hil (by omega) hl]
      by_cases hh : partner n p=i
      · simp [hh]
      · simp [hh, Ne.symm hh]
    · have hne : partner n p ≠ i := by omega
      simp [he,hne]
  unfold charge
  rw [geometricBirths_eq,Finset.sum_congr rfl hpiece]
  change _ = if i%2=1 then _ else _
  rw [if_neg (by omega : ¬i%2=1)]
  have hsum : (∑ p ∈ labels n, if partner n p=i then pairValue n p i else 0) =
      ∑ p ∈ mates n i, pairValue n p i := by simp [mates, Finset.sum_filter]
  rw [hsum]
  by_cases hnon : (mates n i).Nonempty
  · rw [if_pos hnon]
  · rw [if_neg hnon]
    have hr : ¬retained n i := fun h => hnon (mate_exists hip hm h)
    simp [Finset.not_nonempty_iff_eq_empty.mp hnon, stairs, if_neg hr]

theorem ordered_charges (n : ℕ) :
    (peaks n).map (charge n (peaks n)) =
      (oddLegs n).map (numEntry n) ++ ((evenLegs n).map (numEntry n)).reverse := by
  conv_lhs => arg 2; rw [peaks_eq]
  simp only [List.map_append,List.map_reverse,List.map_map]
  congr 1
  · apply List.map_congr_left
    exact fun i hi => charge_odd hi
  · apply congrArg List.reverse
    apply List.map_congr_left
    exact fun i hi => charge_even hi

end OMA.S_oeis_a296508.PrivateProof

theorem OMA.solution : type_of% @OMA.S_oeis_a296508.main := fun n _ =>
  ⟨OMA.S_oeis_a296508.PrivateProof.peaks_pairwise n,
   OMA.S_oeis_a296508.PrivateProof.ordered_charges n⟩
