import OMAReductions.R_oeis_a391714_R1
import Mathlib

/-!
For each coprime pair of successive convergent denominators (u>v>0), there are two
continued fraction prefixes. Each can be followed by any Euclidean state (x>y>0)
for which (ux+vyle M). Counting these states inside the triangle gives the
weight (1/(u(u+v))). Decomposing all pairs by their gcd bounds the unrestricted
sum of these weights by (zeta(2)) times the coprime sum.
-/

namespace A391714Lower

open Finset
open OMA.S_oeis_a391714
open OMA.R_oeis_a391714_R1 (cfList_pos cfList_length_pos)

private abbrev NatPair := Σ _ : ℕ, ℕ

/-- The first row of the inverse Euclidean matrix, with digits in reverse order. -/
private def row : List ℕ → ℕ × ℕ
  | [] => (1, 0)
  | d :: w => (d * (row w).1 + (row w).2, (row w).1)

/-- Apply the inverse Euclidean steps, starting from the last digit of the prefix. -/
private def restore : List ℕ → ℕ × ℕ → ℕ × ℕ
  | [], p => p
  | d :: w, p => restore w (d * p.1 + p.2, p.1)

private def word (b : Bool) (u v : ℕ) : List ℕ :=
  if _hv : 0 < v then
    if v = 1 then
      if b then [u - 1, 1] else [u]
    else u / v :: word b v (u % v)
  else []
termination_by v
decreasing_by exact Nat.mod_lt _ _hv

private lemma coprime_remainder {u v : ℕ} (hc : u.Coprime v) (hv : v ≠ 1) :
    0 < u % v ∧ v.Coprime (u % v) := by
  have hcop : v.Coprime (u % v) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm v (u % v), ← Nat.gcd_rec, Nat.gcd_comm]
    exact hc.gcd_eq_one
  refine ⟨?_, hcop⟩
  by_contra! hz
  have he : u % v = 0 := by omega
  simp [he, hv] at hcop

private lemma word_spec (b : Bool) (u v : ℕ) (hv : 0 < v) (hlt : v < u)
    (hc : u.Coprime v) :
    row (word b u v) = (u, v) ∧ ∀ d ∈ word b u v, 0 < d := by
  induction v using Nat.strong_induction_on generalizing u with
  | _ v ih =>
    rw [word, dif_pos hv]
    split_ifs with h
    · subst v
      simp [row]
      omega
    · subst v
      simp [row]
      omega
    · have hmod := Nat.mod_lt u hv
      obtain ⟨hrem, hcop⟩ := coprime_remainder hc h
      obtain ⟨hr, hd⟩ := ih _ hmod v hrem hmod hcop
      constructor
      · simp only [row, hr]
        rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
      · simp only [List.mem_cons]
        rintro d (rfl | hm)
        · exact Nat.div_pos hlt.le hv
        · exact hd d hm

private lemma word_ne (u v : ℕ) (hv : 0 < v) (hlt : v < u) (hc : u.Coprime v) :
    word false u v ≠ word true u v := by
  induction v using Nat.strong_induction_on generalizing u with
  | _ v ih =>
    rw [word.eq_def false u v, word.eq_def true u v, dif_pos hv, dif_pos hv]
    by_cases h : v = 1
    · simp [h]
    · have hmod := Nat.mod_lt u hv
      obtain ⟨hrem, hcop⟩ := coprime_remainder hc h
      simpa only [if_neg h, ne_eq, List.cons.injEq, true_and] using ih _ hmod v hrem hmod hcop

private lemma restore_fst (w : List ℕ) (p : ℕ × ℕ) :
    (restore w p).1 = (row w).1 * p.1 + (row w).2 * p.2 := by
  induction w generalizing p with
  | nil => simp [restore, row]
  | cons d w ih =>
    rw [restore, ih]
    simp only [row]
    ring

private lemma step_valid {d x y : ℕ} (hd : 0 < d) (hy : 0 < y) (hyx : y < x) :
    0 < x ∧ x < d * x + y := by
  have h := Nat.mul_le_mul_right x (show 1 ≤ d from hd)
  simp only [one_mul] at h
  omega

private lemma restore_spec (w : List ℕ) (p : ℕ × ℕ) (hw : ∀ d ∈ w, 0 < d)
    (hp : 0 < p.2) (hp' : p.2 < p.1) :
    0 < (restore w p).2 ∧ (restore w p).2 < (restore w p).1 ∧
      cfList (restore w p).2 (restore w p).1 = w.reverse ++ cfList p.2 p.1 := by
  induction w generalizing p with
  | nil => simpa [restore] using And.intro hp hp'
  | cons d w ih =>
    obtain ⟨hx, hxy⟩ := step_valid (hw d (List.mem_cons_self ..)) hp hp'
    obtain ⟨h1, h2, h3⟩ := ih (d * p.1 + p.2, p.1)
      (fun a ha => hw a (List.mem_cons_of_mem _ ha)) hx hxy
    refine ⟨h1, h2, ?_⟩
    rw [restore, h3, List.reverse_cons, List.append_assoc]
    simp only [List.singleton_append, cfList_pos _ hx, Nat.mul_comm d p.1,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hp', Nat.mul_add_div hx, Nat.div_eq_of_lt hp', add_zero]

private lemma restore_injective (w : List ℕ) (p q : ℕ × ℕ)
    (h : restore w p = restore w q) : p = q := by
  induction w generalizing p q with
  | nil => exact h
  | cons d w ih =>
    have he := ih _ _ h
    have h1 : p.1 = q.1 := congrArg Prod.snd he
    have h2 : d * p.1 + p.2 = d * q.1 + q.2 := congrArg Prod.fst he
    rw [h1] at h2
    exact Prod.ext h1 (by omega)

private def allPairs (N : ℕ) : Finset NatPair :=
  (Icc 1 N).sigma (fun u => Ico 1 u)

private def prefixes (N : ℕ) : Finset NatPair :=
  (Icc 1 N).sigma (fun u => (Ico 1 u).filter (Nat.Coprime u))

private lemma mem_prefixes {N : ℕ} {p : NatPair} :
    p ∈ prefixes N ↔ 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1.Coprime p.2 := by
  simp only [prefixes, Finset.mem_sigma, mem_Icc, mem_filter, mem_Ico, and_assoc]

private def tails (M u v : ℕ) : Finset NatPair :=
  (range ((M - 3 * u) / (u + v) + 1)).sigma
    (fun y => range ((M - 3 * u - (u + v) * y) / u + 1))

private def data (M N : ℕ) : Finset (Σ _ : NatPair, Bool × NatPair) :=
  (prefixes N).sigma (fun p => (univ : Finset Bool) ×ˢ tails M p.1 p.2)

private def events (M : ℕ) : Finset (Σ _ : ℕ, NatPair) :=
  (Icc 2 M).sigma (fun m => (Ico 1 m).sigma (fun k => range (cfList k m).length))

private def tailState (t : NatPair) : ℕ × ℕ := (t.2 + t.1 + 2, t.1 + 1)

private def event (r : Σ _ : NatPair, Bool × NatPair) : Σ _ : ℕ, NatPair :=
  let w := word r.2.1 r.1.1 r.1.2
  let p := restore w (tailState r.2.2)
  ⟨p.1, p.2, w.length⟩

private lemma data_word {M N : ℕ} {r : Σ _ : NatPair, Bool × NatPair}
    (hr : r ∈ data M N) :
    row (word r.2.1 r.1.1 r.1.2) = (r.1.1, r.1.2) ∧
      ∀ d ∈ word r.2.1 r.1.1 r.1.2, 0 < d := by
  obtain ⟨_, _, hv, hlt, hc⟩ := mem_prefixes.mp (Finset.mem_sigma.mp hr).1
  exact word_spec _ _ _ hv hlt hc

private lemma data_into_events (M N : ℕ) (hN : 3 * N ≤ M) :
    Set.MapsTo event ↑(data M N) ↑(events M) := by
  intro r hr
  let w := word r.2.1 r.1.1 r.1.2
  let t := r.2.2
  let p := restore w (tailState t)
  have hr' : r ∈ data M N := hr
  obtain ⟨hu, huN, hv, hlt, hc⟩ := mem_prefixes.mp (Finset.mem_sigma.mp hr').1
  obtain ⟨hrow, hw⟩ := data_word hr'
  have ht : t ∈ tails M r.1.1 r.1.2 :=
    (Finset.mem_product.mp (Finset.mem_sigma.mp hr').2).2
  obtain ⟨hy, hx⟩ := Finset.mem_sigma.mp ht
  simp only [mem_range, Nat.lt_succ_iff] at hy hx
  have hy' := (Nat.le_div_iff_mul_le (by omega : 0 < r.1.1 + r.1.2)).mp hy
  have hx' := (Nat.le_div_iff_mul_le (by omega : 0 < r.1.1)).mp hx
  obtain ⟨hpos, hlt', hcf⟩ := restore_spec w (tailState t) hw
    (by simp [tailState]) (by simp [tailState])
  change event r ∈ events M
  simp only [event, events, Finset.mem_sigma, mem_Icc, mem_Ico, mem_range]
  change (2 ≤ p.1 ∧ p.1 ≤ M) ∧ (1 ≤ p.2 ∧ p.2 < p.1) ∧ w.length < (cfList p.2 p.1).length
  change 0 < p.2 at hpos
  change p.2 < p.1 at hlt'
  refine ⟨⟨by omega, ?_⟩, ⟨hpos, hlt'⟩, ?_⟩
  · have hMu : 3 * r.1.1 ≤ M := by omega
    dsimp [p]
    rw [restore_fst]
    change (row (word r.2.1 r.1.1 r.1.2)).1 * (tailState t).1 +
      (row (word r.2.1 r.1.1 r.1.2)).2 * (tailState t).2 ≤ M
    rw [hrow]
    dsimp [tailState] at *
    rw [mul_comm t.1] at hy'
    rw [mul_comm t.2] at hx'
    calc
      r.1.1 * (t.2 + t.1 + 2) + r.1.2 * (t.1 + 1)
          = r.1.1 * t.2 + (r.1.1 + r.1.2) * t.1 + (2 * r.1.1 + r.1.2) := by ring
      _ ≤ M := by omega
  · rw [hcf, List.length_append, List.length_reverse]
    have := cfList_length_pos (tailState t).1 (by simp [tailState] : 0 < (tailState t).2)
    omega

private lemma data_event_inj (M N : ℕ) : Set.InjOn event ↑(data M N) := by
  intro r hr s hs he
  let wr := word r.2.1 r.1.1 r.1.2
  let ws := word s.2.1 s.1.1 s.1.2
  let pr := restore wr (tailState r.2.2)
  let ps := restore ws (tailState s.2.2)
  have he1 : pr.1 = ps.1 := congrArg Sigma.fst he
  have he2 : pr.2 = ps.2 := congrArg (fun e => e.2.1) he
  have he3 : wr.length = ws.length := congrArg (fun e => e.2.2) he
  obtain ⟨hrr, hdr⟩ := data_word (show r ∈ data M N from hr)
  obtain ⟨hrs, hds⟩ := data_word (show s ∈ data M N from hs)
  obtain ⟨_, _, hcr⟩ := restore_spec wr (tailState r.2.2) hdr
    (by simp [tailState]) (by simp [tailState])
  obtain ⟨_, _, hcs⟩ := restore_spec ws (tailState s.2.2) hds
    (by simp [tailState]) (by simp [tailState])
  change cfList pr.2 pr.1 = _ at hcr
  change cfList ps.2 ps.1 = _ at hcs
  rw [he1, he2, hcs] at hcr
  have hw : wr = ws := by
    apply List.reverse_inj.mp
    have htake (w l : List ℕ) : (w.reverse ++ l).take w.length = w.reverse := by
      simpa only [List.length_reverse] using (List.take_left (l₁ := w.reverse) (l₂ := l))
    have ht := congrArg (List.take wr.length) hcr
    change (ws.reverse ++ _).take wr.length = (wr.reverse ++ _).take wr.length at ht
    rw [htake, he3, htake] at ht
    exact ht.symm
  have hq : r.1 = s.1 := by
    change row wr = _ at hrr
    change row ws = _ at hrs
    rw [hw, hrs] at hrr
    exact Sigma.ext (congrArg Prod.fst hrr.symm) (heq_of_eq (congrArg Prod.snd hrr.symm))
  have hb : r.2.1 = s.2.1 := by
    have hh := mem_prefixes.mp (Finset.mem_sigma.mp (show r ∈ data M N from hr)).1
    have hn := word_ne r.1.1 r.1.2 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2
    dsimp [wr, ws] at hw
    rw [← hq] at hw
    cases hrb : r.2.1 <;> cases hsb : s.2.1 <;> simp_all
  have ht : r.2.2 = s.2.2 := by
    have hrestore : restore wr (tailState r.2.2) = restore wr (tailState s.2.2) := by
      rw [hw]
      exact (congrArg (fun w => restore w (tailState r.2.2)) hw).symm.trans (Prod.ext he1 he2)
    have htail := restore_injective _ _ _ hrestore
    have ha := congrArg Prod.fst htail
    have hb' := congrArg Prod.snd htail
    dsimp [tailState] at ha hb'
    exact Sigma.ext (by omega) (heq_of_eq (by omega))
  exact Sigma.ext hq (heq_of_eq (Prod.ext hb ht))

private lemma div_le_floor_succ (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

private lemma cast_sum_range (R : ℕ) (hR : 1 ≤ R) :
    ∑ y ∈ range R, (y : ℝ) = (R : ℝ) * ((R : ℝ) - 1) / 2 := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two R)
  push_cast [Nat.cast_sub hR] at h
  linarith

private lemma count_tails (M u v : ℕ) (hu : 0 < u) (hMu : 3 * u ≤ M) :
    ((M : ℝ) - 3 * u) ^ 2 / (2 * ((u : ℝ) * (u + v))) ≤ (tails M u v).card := by
  let T := M - 3 * u
  let D := u + v
  let R := T / D + 1
  let z : ℝ := (T : ℝ) / D
  have hD : 0 < D := by dsimp [D]; omega
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hR : 1 ≤ R := Nat.succ_le_succ (Nat.zero_le _)
  have hT : (T : ℝ) = (M : ℝ) - 3 * u := by
    dsimp [T]
    rw [Nat.cast_sub hMu]
    push_cast
    ring
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzR : z ≤ R := div_le_floor_succ T D hD
  have hRz : (R : ℝ) - 1 ≤ z := by
    have h := Nat.div_mul_le_self T D
    have h' : ((T / D : ℕ) : ℝ) * D ≤ T := by exact_mod_cast h
    simpa [R, z, le_div_iff₀ hDR] using h'
  have hsum : z ^ 2 / 2 ≤ ∑ y ∈ range R, (z - (y : ℝ)) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, cast_sum_range R hR]
    calc
      z ^ 2 / 2 ≤ (R : ℝ) * z / 2 := by nlinarith [mul_nonneg hz (sub_nonneg.mpr hzR)]
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg R) (sub_nonneg.mpr hRz)]
  change ((M : ℝ) - 3 * u) ^ 2 / (2 * ((u : ℝ) * (u + v))) ≤
    (((range R).sigma (fun y => range ((T - D * y) / u + 1))).card : ℝ)
  rw [card_sigma, Nat.cast_sum]
  simp only [card_range]
  calc
    ((M : ℝ) - 3 * u) ^ 2 / (2 * ((u : ℝ) * (u + v))) = (D : ℝ) / u * (z ^ 2 / 2) := by
      rw [← hT]
      have he : (D : ℝ) = (u : ℝ) + v := by simp [D]
      dsimp only [z]
      rw [← he]
      field_simp
    _ ≤ (D : ℝ) / u * ∑ y ∈ range R, (z - (y : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro y hy
      have hy' : D * y ≤ T := by
        rw [mul_comm]
        apply (Nat.le_div_iff_mul_le hD).mp
        simpa [R] using mem_range.mp hy
      calc
        (D : ℝ) / u * (z - (y : ℝ)) = ((T - D * y : ℕ) : ℝ) / u := by
          rw [Nat.cast_sub hy', Nat.cast_mul]
          dsimp only [z]
          field_simp
        _ ≤ _ := div_le_floor_succ _ _ hu

private noncomputable def weight (p : NatPair) : ℝ :=
  1 / ((p.1 : ℝ) * ((p.1 : ℝ) + p.2))

private noncomputable def coprimeWeight (N : ℕ) : ℝ := ∑ p ∈ prefixes N, weight p

private lemma count_steps (M N : ℕ) (hN : 3 * N ≤ M) :
    ((M : ℝ) - 3 * N) ^ 2 * coprimeWeight N ≤
      ∑ m ∈ Icc 2 M, ∑ k ∈ Ico 1 m, ((cfList k m).length : ℝ) := by
  have hcard := card_le_card_of_injOn event (data_into_events M N hN) (data_event_inj M N)
  have hc : ((data M N).card : ℝ) ≤ (events M).card := by exact_mod_cast hcard
  simp only [data, events, card_sigma, card_product, card_univ, Fintype.card_bool, card_range,
    Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hc
  apply le_trans _ hc
  rw [coprimeWeight, mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hu, huN, _, _, _⟩ := mem_prefixes.mp hp
  have hMu : 3 * p.1 ≤ M := by omega
  have h := count_tails M p.1 p.2 hu hMu
  have hMR : (3 : ℝ) * N ≤ M := by exact_mod_cast hN
  have huNR : (p.1 : ℝ) ≤ N := by exact_mod_cast huN
  have hs : ((M : ℝ) - 3 * N) ^ 2 ≤ ((M : ℝ) - 3 * p.1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc
    ((M : ℝ) - 3 * N) ^ 2 * weight p ≤ ((M : ℝ) - 3 * p.1) ^ 2 * weight p :=
      mul_le_mul_of_nonneg_right hs (by unfold weight; positivity)
    _ = 2 * (((M : ℝ) - 3 * p.1) ^ 2 / (2 * ((p.1 : ℝ) * (p.1 + (p.2 : ℝ))))) := by
      unfold weight
      rw [mul_one_div, ← mul_div_assoc, mul_comm 2, mul_comm 2 ((p.1 : ℝ) * (p.1 + (p.2 : ℝ))),
        mul_div_mul_right _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

private def gcdIndex (p : NatPair) : ℕ × NatPair :=
  let d := p.1.gcd p.2
  (d, ⟨p.1 / d, p.2 / d⟩)

private lemma gcdIndex_cancel (p : NatPair) :
    (gcdIndex p).2.1 * (gcdIndex p).1 = p.1 ∧
      (gcdIndex p).2.2 * (gcdIndex p).1 = p.2 :=
  ⟨Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)⟩

private lemma gcdIndex_injective : Function.Injective gcdIndex := by
  intro p q h
  obtain ⟨hpa, hpb⟩ := gcdIndex_cancel p
  obtain ⟨hqa, hqb⟩ := gcdIndex_cancel q
  rw [h, hqa] at hpa
  rw [h, hqb] at hpb
  exact Sigma.ext hpa.symm (heq_of_eq hpb.symm)

private lemma gcdIndex_mem {N : ℕ} {p : NatPair} (hp : p ∈ allPairs N) :
    gcdIndex p ∈ (Icc 1 N) ×ˢ prefixes N := by
  obtain ⟨hu, hN, hv, huv⟩ : 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 < p.1 := by
    simpa only [allPairs, Finset.mem_sigma, mem_Icc, mem_Ico, and_assoc] using hp
  let d := p.1.gcd p.2
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hu
  obtain ⟨ha, hb⟩ := gcdIndex_cancel p
  change p.1 / d * d = p.1 at ha
  change p.2 / d * d = p.2 at hb
  have hvd : 1 ≤ p.2 / d := by
    by_contra! h
    have hz : p.2 / d = 0 := Nat.lt_one_iff.mp h
    rw [hz, zero_mul] at hb
    omega
  have hlt : p.2 / d < p.1 / d := by
    apply Nat.lt_of_mul_lt_mul_right
    rw [ha, hb]
    exact huv
  rw [mem_product]
  constructor
  · exact mem_Icc.mpr ⟨hd, (Nat.gcd_le_left _ hu).trans hN⟩
  · rw [mem_prefixes]
    exact ⟨hvd.trans hlt.le, (Nat.div_le_self _ _).trans hN, hvd, hlt,
      Nat.coprime_div_gcd_div_gcd hd⟩

private noncomputable def scaledWeight (q : ℕ × NatPair) : ℝ :=
  (1 / (q.1 : ℝ) ^ 2) * weight q.2

private lemma weight_gcdIndex (p : NatPair) : weight p = scaledWeight (gcdIndex p) := by
  let q := gcdIndex p
  obtain ⟨ha, hb⟩ := gcdIndex_cancel p
  have haR : (q.2.1 : ℝ) * q.1 = p.1 := by exact_mod_cast ha
  have hbR : (q.2.2 : ℝ) * q.1 = p.2 := by exact_mod_cast hb
  change 1 / ((p.1 : ℝ) * ((p.1 : ℝ) + p.2)) =
    (1 / (q.1 : ℝ) ^ 2) * (1 / ((q.2.1 : ℝ) * ((q.2.1 : ℝ) + q.2.2)))
  rw [← haR, ← hbR, one_div_mul_one_div ((q.1 : ℝ) ^ 2) ((q.2.1 : ℝ) * ((q.2.1 : ℝ) + q.2.2))]
  exact congrArg (fun x : ℝ => 1 / x) (by ring)

private lemma weight_nonneg (p : NatPair) : 0 ≤ weight p := by
  unfold weight
  positivity

private lemma coprimeWeight_nonneg (N : ℕ) : 0 ≤ coprimeWeight N :=
  sum_nonneg (fun p _ => weight_nonneg p)

private lemma sum_inv_sq_le (s : Finset ℕ) :
    ∑ d ∈ s, 1 / (d : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  rw [← hasSum_zeta_two.tsum_eq]
  exact hasSum_zeta_two.summable.sum_le_tsum s (fun d _ => by positivity)

private lemma compare_weights (N : ℕ) :
    ∑ p ∈ allPairs N, weight p ≤ (Real.pi ^ 2 / 6) * coprimeWeight N := by
  classical
  calc
    ∑ p ∈ allPairs N, weight p = ∑ p ∈ allPairs N, scaledWeight (gcdIndex p) :=
      sum_congr rfl (fun p _ => weight_gcdIndex p)
    _ = ∑ q ∈ (allPairs N).image gcdIndex, scaledWeight q :=
      (Finset.sum_image (fun _ _ _ _ h => gcdIndex_injective h)).symm
    _ ≤ ∑ q ∈ (Icc 1 N) ×ˢ prefixes N, scaledWeight q :=
      sum_le_sum_of_subset_of_nonneg
        (by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
          exact gcdIndex_mem hp)
        (fun q _ _ => mul_nonneg (by positivity) (weight_nonneg q.2))
    _ = (∑ d ∈ Icc 1 N, 1 / (d : ℝ) ^ 2) * coprimeWeight N := by
      rw [sum_product, sum_mul]
      refine sum_congr rfl (fun d _ => ?_)
      simp only [scaledWeight, coprimeWeight, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_inv_sq_le _) (coprimeWeight_nonneg N)

private lemma log_succ_bound {x : ℝ} (hx : 0 < x) :
    Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hp : 0 < x + 1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hp hx)
  rw [Real.log_div hp.ne' hx.ne'] at h
  convert h using 1
  field_simp
  ring

private lemma log_interval (c a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (c + b : ℕ) - Real.log (c + a : ℕ) ≤ ∑ i ∈ Ico a b, 1 / ((c : ℝ) + i) := by
  rw [← sum_Ico_sub (fun i : ℕ => Real.log (c + i : ℕ)) hab]
  apply sum_le_sum
  intro i hi
  have hci : 0 < c + i := by have := (mem_Ico.mp hi).1; omega
  have hciR : (0 : ℝ) < (c : ℝ) + i := by exact_mod_cast hci
  push_cast
  rw [← add_assoc]
  exact log_succ_bound hciR

private lemma row_weight (u : ℕ) (hu : 1 ≤ u) :
    Real.log 2 * (1 / (u : ℝ)) - 1 / (u : ℝ) ^ 2 ≤
      ∑ v ∈ Ico 1 u, weight ⟨u, v⟩ := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hl := log_interval u 1 u le_rfl hu
  push_cast at hl
  have he : Real.log ((u : ℝ) + u) = Real.log 2 + Real.log u := by
    rw [← two_mul, Real.log_mul (by norm_num) huR.ne']
  rw [he] at hl
  have hw : Real.log 2 - 1 / (u : ℝ) ≤ ∑ v ∈ Ico 1 u, 1 / ((u : ℝ) + v) := by
    linarith [log_succ_bound huR]
  calc
    Real.log 2 * (1 / (u : ℝ)) - 1 / (u : ℝ) ^ 2 =
        (1 / (u : ℝ)) * (Real.log 2 - 1 / (u : ℝ)) := by
      rw [mul_sub, mul_comm (1 / (u : ℝ)) (Real.log 2), ← pow_two]
      simp
    _ ≤ (1 / (u : ℝ)) * ∑ v ∈ Ico 1 u, 1 / ((u : ℝ) + v) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl (fun v _ => one_div_mul_one_div _ _)

private lemma allWeight_lower (N : ℕ) (hN : 1 ≤ N) :
    Real.log 2 * Real.log N - Real.pi ^ 2 / 6 ≤ ∑ p ∈ allPairs N, weight p := by
  have hlog := log_interval 0 1 N (by norm_num) hN
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.log_one, sub_zero] at hlog
  have hh : Real.log N ≤ ∑ u ∈ Icc 1 N, 1 / (u : ℝ) :=
    hlog.trans (sum_le_sum_of_subset_of_nonneg (f := fun u : ℕ => 1 / (u : ℝ))
      (fun i hi => mem_Icc.mpr ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.le⟩)
      (fun i _ _ => by positivity))
  calc
    Real.log 2 * Real.log N - Real.pi ^ 2 / 6 ≤
        Real.log 2 * (∑ u ∈ Icc 1 N, 1 / (u : ℝ)) - ∑ u ∈ Icc 1 N, 1 / (u : ℝ) ^ 2 :=
      sub_le_sub (mul_le_mul_of_nonneg_left hh (Real.log_nonneg (by norm_num))) (sum_inv_sq_le _)
    _ = ∑ u ∈ Icc 1 N, (Real.log 2 * (1 / (u : ℝ)) - 1 / (u : ℝ) ^ 2) := by
      rw [mul_sum, sum_sub_distrib]
    _ ≤ _ := by
      rw [allPairs, sum_sigma]
      exact sum_le_sum (fun u hu => row_weight u (mem_Icc.mp hu).1)

private noncomputable def coefficient : ℝ := 6 * Real.log 2 / Real.pi ^ 2

private lemma coefficient_pos : 0 < coefficient :=
  div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (by positivity)

private lemma coprimeWeight_lower (N : ℕ) (hN : 1 ≤ N) :
    coefficient * Real.log N - 1 ≤ coprimeWeight N := by
  have hz : (0 : ℝ) < Real.pi ^ 2 / 6 := by positivity
  have h := (allWeight_lower N hN).trans (compare_weights N)
  have he : (Real.pi ^ 2 / 6) * (coefficient * Real.log N - 1) =
      Real.log 2 * Real.log N - Real.pi ^ 2 / 6 := by
    unfold coefficient
    field_simp
  apply (mul_le_mul_iff_right₀ hz).mp
  rw [he]
  exact h

private theorem lower_bound : OMA.R_oeis_a391714_R1.H1 := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (max (6 : ℝ) (12 * coefficient / ε))
  have hK6 : (6 : ℝ) < K := (le_max_left _ _).trans_lt hK
  have hKR : (0 : ℝ) < K := by linarith
  have hKn : 0 < K := by exact_mod_cast hKR
  have hK3 : 3 ≤ K := by exact_mod_cast (show (3 : ℝ) ≤ K by linarith)
  have hc := coefficient_pos
  have hsmall : 6 * coefficient / (K : ℝ) ≤ ε / 2 := by
    have hh := (le_max_right (6 : ℝ) (12 * coefficient / ε)).trans_lt hK
    rw [div_lt_iff₀ hε] at hh
    rw [div_le_iff₀ hKR]
    linarith
  let L : ℝ := 1 - 3 / (K : ℝ)
  let factor : ℝ := L ^ 2
  have hL : 0 ≤ L := by
    dsimp [L]
    rw [sub_nonneg, div_le_iff₀ hKR]
    linarith
  have hfactor : 0 ≤ factor := sq_nonneg L
  have hfactor1 : factor ≤ 1 := by
    have hL1 : L ≤ 1 := sub_le_self _ (by positivity)
    simpa [factor] using pow_le_pow_left₀ hL hL1 2
  have hfactorc : coefficient - ε / 2 ≤ factor * coefficient := by
    have he : factor * coefficient =
        coefficient - 6 * coefficient / (K : ℝ) + (3 / (K : ℝ)) ^ 2 * coefficient := by
      dsimp [factor, L]
      ring
    rw [he]
    have hn : 0 ≤ (3 / (K : ℝ)) ^ 2 * coefficient := by positivity
    linarith
  let C : ℝ := coefficient * Real.log (2 * (K : ℝ)) + 1
  have hC : 0 ≤ C := by
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (K : ℝ) by linarith)
    exact add_nonneg (mul_nonneg hc.le hl) zero_le_one
  have hlog : Filter.Tendsto (fun M : ℕ => Real.log M) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    (hlog.eventually (Filter.eventually_ge_atTop (2 * C / ε)))
  refine ⟨max (2 * K) B, fun M hM => ?_⟩
  have hM2K : 2 * K ≤ M := (le_max_left _ _).trans hM
  have hlogLarge := hB M ((le_max_right _ _).trans hM)
  change 2 * C / ε ≤ Real.log M at hlogLarge
  rw [div_le_iff₀ hε] at hlogLarge
  let N := M / K
  have hN : 1 ≤ N := (Nat.le_div_iff_mul_le hKn).mpr (by omega)
  have hKN : K * N ≤ M := Nat.mul_div_le M K
  have h3N : 3 * N ≤ M := (Nat.mul_le_mul_right N hK3).trans hKN
  have hMN : M ≤ (2 * K) * N := by
    have hstep : N + 1 ≤ 2 * N := by omega
    calc M ≤ K * (N + 1) := (Nat.lt_mul_div_succ M hKn).le
      _ ≤ K * (2 * N) := Nat.mul_le_mul_left K hstep
      _ = (2 * K) * N := by ring
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hlogM : 0 ≤ Real.log M :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have hlogN : Real.log M - Real.log (2 * (K : ℝ)) ≤ Real.log N := by
    have h := Real.log_le_log hMpos (show (M : ℝ) ≤ (2 * (K : ℝ)) * N by exact_mod_cast hMN)
    rw [Real.log_mul (by positivity) (by exact_mod_cast (show N ≠ 0 by omega))] at h
    linarith
  have hNdiv : (N : ℝ) ≤ (M : ℝ) / K := by
    rw [le_div_iff₀ hKR, mul_comm]
    exact_mod_cast hKN
  have hs : factor * (M : ℝ) ^ 2 ≤ ((M : ℝ) - 3 * N) ^ 2 := by
    have hres : L * (M : ℝ) ≤ (M : ℝ) - 3 * N := by
      have he : L * (M : ℝ) = (M : ℝ) - 3 * ((M : ℝ) / K) := by
        dsimp [L]
        ring
      rw [he]
      linarith
    simpa only [factor, mul_pow] using pow_le_pow_left₀ (mul_nonneg hL hMpos.le) hres 2
  have hweighted : (coefficient - ε) * Real.log M ≤ factor * (coefficient * Real.log N - 1) := by
    calc
      (coefficient - ε) * Real.log M ≤ (factor * coefficient) * Real.log M - C := by
        have h := mul_le_mul_of_nonneg_right hfactorc hlogM
        linarith
      _ ≤ factor * (coefficient * Real.log M - C) := by
        have h := mul_le_mul_of_nonneg_right hfactor1 hC
        linarith
      _ ≤ factor * (coefficient * Real.log N - 1) := by
        apply mul_le_mul_of_nonneg_left _ hfactor
        have h := mul_le_mul_of_nonneg_left hlogN hc.le
        dsimp [C]
        linarith
  change (coefficient - ε) * ((M : ℝ) ^ 2 * Real.log M) ≤ _
  calc
    (coefficient - ε) * ((M : ℝ) ^ 2 * Real.log M)
        = (M : ℝ) ^ 2 * ((coefficient - ε) * Real.log M) := by ring
    _ ≤ (M : ℝ) ^ 2 * (factor * (coefficient * Real.log N - 1)) :=
      mul_le_mul_of_nonneg_left hweighted (sq_nonneg _)
    _ = (factor * (M : ℝ) ^ 2) * (coefficient * Real.log N - 1) := by ring
    _ ≤ (factor * (M : ℝ) ^ 2) * coprimeWeight N :=
      mul_le_mul_of_nonneg_left (coprimeWeight_lower N hN) (mul_nonneg hfactor (sq_nonneg _))
    _ ≤ ((M : ℝ) - 3 * N) ^ 2 * coprimeWeight N :=
      mul_le_mul_of_nonneg_right hs (coprimeWeight_nonneg N)
    _ ≤ _ := count_steps M N h3N

end A391714Lower

theorem OMA.solution : OMA.R_oeis_a391714_R1.H1 := A391714Lower.lower_bound
