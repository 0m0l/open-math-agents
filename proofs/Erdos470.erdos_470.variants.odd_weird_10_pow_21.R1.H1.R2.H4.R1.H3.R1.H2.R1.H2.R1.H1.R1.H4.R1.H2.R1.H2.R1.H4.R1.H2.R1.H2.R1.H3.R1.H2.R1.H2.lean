-- Credit: @MBimrose
import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Proof of a rank-twelve odd weird box via an analytic tail bound and AM-GM. -/

-- Formalizes the proof of Fang, arXiv:2207.12906, 2022.

open Finset ArithmeticFunction

namespace Box208

def prodPow (slots : List (Nat × Nat)) : Nat :=
  (slots.map fun x => x.1 ^ x.2).prod

def geomProd (slots : List (Nat × Nat)) : Nat :=
  (slots.map fun x => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i).prod

lemma prime_not_dvd_prod {p : Nat} (hp : p.Prime) :
    ∀ {L : List (Nat × Nat)}, (∀ x ∈ L, x.1.Prime) →
      (∀ x ∈ L, x.1 ≠ p) →
      (L.map fun x => x.1 ^ x.2).prod ≠ 0 →
      ¬ p ∣ (L.map fun x => x.1 ^ x.2).prod := by
  intro L hprime hne hpos
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  | cons a t ih =>
    intro hdvd
    rw [List.map_cons, List.prod_cons] at hdvd
    have hpa : a.1.Prime := hprime a (by simp)
    have hpa_ne : a.1 ≠ p := hne a (by simp)
    have hnot : ¬ p ∣ a.1 ^ a.2 := by
      intro h
      have h1 : p ∣ a.1 := hp.dvd_of_dvd_pow h
      exact hpa_ne ((Nat.prime_dvd_prime_iff_eq hp hpa).mp h1).symm
    have htprime : ∀ x ∈ t, x.1.Prime := by intro x hx; exact hprime x (by simp [hx])
    have htne : ∀ x ∈ t, x.1 ≠ p := by intro x hx; exact hne x (by simp [hx])
    have htpos : (t.map fun x => x.1 ^ x.2).prod ≠ 0 := by
      intro h0
      apply hpos
      simp [List.prod_cons, h0]
    have hrest : ¬ p ∣ (t.map fun x => x.1 ^ x.2).prod := ih htprime htne htpos
    exact (hp.dvd_mul.mp hdvd).elim hnot hrest

lemma map_pow_prod_ne_zero (L : List (Nat × Nat))
    (h : ∀ x ∈ L, x.1.Prime) : (L.map fun x => x.1 ^ x.2).prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (pow_ne_zero _ (h a (by simp)).ne_zero)
      (ih (fun x hx => h x (by simp [hx])))

lemma sigma_prod_pow_list (L : List (Nat × Nat))
    (hprime : ∀ x ∈ L, x.1.Prime)
    (hnd : (L.map Prod.fst).Nodup) :
    ArithmeticFunction.sigma 1 (prodPow L) = geomProd L := by
  induction L with
  | nil => simp [prodPow, geomProd]
  | cons a t ih =>
    obtain ⟨p, e⟩ := a
    have hp : p.Prime := hprime (p,e) (by simp)
    have hrestprime : ∀ x ∈ t, x.1.Prime := by
      intro x hx; exact hprime x (by simp [hx])
    have hrestnd : (t.map Prod.fst).Nodup := by
      simpa using (List.nodup_cons.mp hnd).2
    have hpnotmem : p ∉ t.map Prod.fst := (List.nodup_cons.mp hnd).1
    have hne : ∀ x ∈ t, x.1 ≠ p := by
      intro x hx hxp
      apply hpnotmem
      rw [← hxp]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    have htpos : (t.map fun x => x.1 ^ x.2).prod ≠ 0 :=
      map_pow_prod_ne_zero t hrestprime
    have hnotdvd : ¬ p ∣ (t.map fun x => x.1 ^ x.2).prod :=
      prime_not_dvd_prod hp hrestprime hne htpos
    have hcop : Nat.Coprime (p ^ e) (t.map fun x => x.1 ^ x.2).prod := by
      have hpcop : Nat.Coprime p (t.map fun x => x.1 ^ x.2).prod :=
        (Nat.Prime.coprime_iff_not_dvd hp).mpr hnotdvd
      rcases e with _ | e
      · simp
      · rw [Nat.coprime_pow_left_iff (Nat.succ_pos e)]
        exact hpcop
    calc
      ArithmeticFunction.sigma 1 (prodPow ((p, e) :: t)) =
          ArithmeticFunction.sigma 1 ((p ^ e) * (t.map fun x => x.1 ^ x.2).prod) := by
            simp [prodPow, List.map_cons, List.prod_cons]
      _ = ArithmeticFunction.sigma 1 (p ^ e) * ArithmeticFunction.sigma 1 (t.map fun x => x.1 ^ x.2).prod := by
            rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
      _ = (∑ i ∈ Finset.range (e + 1), p ^ i) * geomProd t := by
            have ih' : ArithmeticFunction.sigma 1 ((t.map fun x => x.1 ^ x.2).prod) = geomProd t := by
              simpa [prodPow] using ih hrestprime hrestnd
            rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, ih']
      _ = geomProd ((p, e) :: t) := by
            simp [geomProd, List.map_cons, List.prod_cons]

lemma one_add_sum_le_prod_finset (s : Finset Nat) (f : Nat → ℝ)
    (h : ∀ x ∈ s, 0 ≤ f x) :
    1 + ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 + f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hf : 0 ≤ f a := h a (by simp)
    have hrest : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg fun x hx => h x (by simp [hx])
    have hprod : 0 ≤ ∏ x ∈ s, (1 + f x) :=
      Finset.prod_nonneg fun x hx => by
        have := h x (by simp [hx]); linarith
    have ih' := ih (fun x hx => h x (by simp [hx]))
    have hP1 : 1 ≤ ∏ x ∈ s, (1 + f x) := by linarith
    have hmul : f a ≤ f a * ∏ x ∈ s, (1 + f x) := by nlinarith
    nlinarith

private lemma tail_ratio_lower (l : List Nat) (hlen : l.length = 7)
    (hnd : l.Nodup) (hpos : ∀ p ∈ l, 0 < p)
    (hcap : (l.prod : ℝ) < (231/2 : ℝ)^7) :
    (35/33 : ℝ) ≤ ((l.map (fun p : Nat => p + 1)).prod : ℝ) / (l.prod : ℝ) := by
  classical
  let s : Finset Nat := l.toFinset
  have hcard : s.card = 7 := by
    dsimp [s]
    exact (List.toFinset_card_of_nodup hnd).trans hlen
  have hPnat : (∏ x ∈ s, x) = l.prod := by
    dsimp [s]
    simpa using List.prod_toFinset (f := id) hnd
  have hQnat : (∏ x ∈ s, (x+1)) = (l.map (fun p => p+1)).prod := by
    dsimp [s]
    simpa using List.prod_toFinset (f := fun x : Nat => x+1) hnd
  have hP : (∏ x ∈ s, (x : ℝ)) = (l.prod : ℝ) := by
    rw [← hPnat]
    push_cast
    rfl
  have hQ : (∏ x ∈ s, ((x : ℝ) + 1)) = ((l.map (fun p : Nat => p + 1)).prod : ℝ) := by
    rw [← hQnat]
    push_cast
    rfl
  have hxpos : ∀ x ∈ s, 0 < (x : ℝ) := by
    intro x hx
    exact_mod_cast hpos x (by
      dsimp [s] at hx
      exact List.mem_toFinset.mp hx)
  have hPpos : 0 < ∏ x ∈ s, (x : ℝ) :=
    Finset.prod_pos fun x hx => hxpos x hx
  have hPle : (∏ x ∈ s, (x : ℝ)) ≤ (231/2 : ℝ)^7 := by
    rw [hP]; exact le_of_lt hcap
  let y : Nat → ℝ := fun x => (231/2 : ℝ) * (x : ℝ)⁻¹
  have hyprod : 1 ≤ ∏ x ∈ s, y x := by
    have heq : (∏ x ∈ s, y x) = (231/2 : ℝ)^7 / (∏ x ∈ s, (x : ℝ)) := by
      dsimp [y]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const, hcard]
      ring
    rw [heq]
    exact (one_le_div hPpos).mpr hPle
  have hsum_nonneg : 0 ≤ ∑ x ∈ s, (y x - 1) := by
    have hexp : (1 : ℝ) ≤ Real.exp (∑ x ∈ s, (y x - 1)) := by
      rw [Real.exp_sum]
      refine hyprod.trans ?_
      refine Finset.prod_le_prod (fun x hx => ?_) (fun x hx => ?_)
      · dsimp [y]
        exact mul_nonneg (by norm_num) (inv_nonneg.mpr (hxpos x hx).le)
      · dsimp [y]
        simpa using (Real.add_one_le_exp (y x - 1))
    exact Real.one_le_exp_iff.mp hexp
  have hS : (7 : ℝ) ≤ (231/2 : ℝ) * ∑ x ∈ s, (x : ℝ)⁻¹ := by
    have hy_sum : ∑ x ∈ s, y x = (231/2 : ℝ) * ∑ x ∈ s, (x : ℝ)⁻¹ := by
      dsimp [y]
      rw [Finset.mul_sum]
    have hsplit : ∑ x ∈ s, (y x - 1) = ∑ x ∈ s, y x - 7 := by
      rw [Finset.sum_sub_distrib]
      simp [Finset.sum_const, hcard]
    linarith
  have hSbound : (7 : ℝ) / (231/2 : ℝ) ≤ ∑ x ∈ s, (x : ℝ)⁻¹ := by
    nlinarith
  have hprod_inv : 1 + ∑ x ∈ s, (x : ℝ)⁻¹ ≤ ∏ x ∈ s, (1 + (x : ℝ)⁻¹) :=
    one_add_sum_le_prod_finset s (fun x => (x : ℝ)⁻¹) (fun x hx => (inv_pos.mpr (hxpos x hx)).le)
  have hQoverP : (∏ x ∈ s, (1 + (x : ℝ)⁻¹)) =
      (∏ x ∈ s, ((x : ℝ) + 1)) / (∏ x ∈ s, (x : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro x hx
    have hxne : (x : ℝ) ≠ 0 := ne_of_gt (hxpos x hx)
    field_simp [hxne]
  rw [← hP, ← hQ]
  calc
    (35/33 : ℝ) = 1 + (7 : ℝ) / (231/2 : ℝ) := by norm_num
    _ ≤ 1 + ∑ x ∈ s, (x : ℝ)⁻¹ := by linarith
    _ ≤ ∏ x ∈ s, (1 + (x : ℝ)⁻¹) := hprod_inv
    _ = (∏ x ∈ s, ((x : ℝ) + 1)) / (∏ x ∈ s, (x : ℝ)) := hQoverP

end Box208


open Box208

private lemma prod_pow_pos (L : List (Nat × Nat))
    (h : ∀ x ∈ L, Nat.Prime x.1) : 0 < (L.map fun x => x.1 ^ x.2).prod := by
  apply List.prod_pos
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact pow_pos (h x hx).pos _

namespace Box208

private def locked (s : Nat × Nat × Bool) (x : Nat × Nat) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private lemma forall₂_fsts {slots : List (Nat × Nat × Bool)} {xs : List (Nat × Nat)}
    (h : List.Forall₂ locked slots xs) :
    slots.map Prod.fst = xs.map Prod.fst := by
  induction h with
  | nil => simp
  | cons hst htail ih =>
    rcases hst with ⟨_, hpeq, _, _⟩
    simp [hpeq, ih]

private lemma forall₂_prod_dvd {slots : List (Nat × Nat × Bool)} {xs : List (Nat × Nat)}
    (h : List.Forall₂ locked slots xs) :
    (slots.map fun s => s.1 ^ s.2.1).prod ∣ (xs.map fun x => x.1 ^ x.2).prod := by
  induction h with
  | nil => simp
  | cons hst htail ih =>
    rcases hst with ⟨_, hpeq, hle, _⟩
    simp only [List.map_cons, List.prod_cons]
    rw [hpeq]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hle) ih

private lemma tail_facts (ys : List (Nat × Nat)) (cut : Nat)
    (h : ys.foldr (fun x (rest : Nat → Prop) p =>
      p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ => True) cut) :
    (∀ p ∈ ys.map Prod.fst, cut ≤ p ∧ 2 < p ∧ Nat.Prime p ∧ 0 < p) ∧
    (ys.map Prod.fst).prod ∣ (ys.map fun x => x.1 ^ x.2).prod := by
  induction ys generalizing cut with
  | nil => simp
  | cons a ys ih =>
    rcases a with ⟨p, e⟩
    simp only [List.foldr_cons] at h
    obtain ⟨hcut, h2, hpr, _, he, htail⟩ := h
    obtain ⟨hinfo, hdvd⟩ := ih (p + 2) htail
    constructor
    · intro q hq
      simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hmem
      · exact ⟨hcut, h2, hpr, hpr.pos⟩
      · obtain ⟨h1, h2', h3, h4⟩ := hinfo q hmem
        exact ⟨by omega, h2', h3, h4⟩
    · simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_dvd_mul (dvd_pow_self p he.ne') hdvd


private lemma geom_tail (l : List Nat) :
    (l.map (fun p : Nat => ((p,1) : Nat×Nat)) |>.map (fun x : Nat×Nat =>
      ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
    (l.map (fun p : Nat => p + 1)).prod := by
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp [Finset.sum_range_succ]
  omega

end Box208

open Box208

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2
  intro fitsBox closed xs ys data order
  obtain ⟨hx, hy, hlen⟩ := data
  let slotData : List (Nat × Nat × Bool) :=
    [(3,1,true),(7,3,true),(11,1,true),(17,1,true),(19,1,false)]
  have hx' : List.Forall₂ locked slotData xs := hx
  have hpref : (slotData.map fun s => s.1 ^ s.2.1).prod ∣
      (xs.map fun x => x.1 ^ x.2).prod := forall₂_prod_dvd hx'
  have hpref_val : (slotData.map fun s => s.1 ^ s.2.1).prod = 3656037 := by
    norm_num [slotData]
  have hD0dvd : 3656037 ∣ (xs.map fun x => x.1 ^ x.2).prod := by
    rw [← hpref_val]; exact hpref
  obtain ⟨htail_info, htail_dvd⟩ := tail_facts ys 21 hy
  let l : List Nat := ys.map Prod.fst
  have hlenl : l.length = 7 := by simpa [l] using hlen
  have hposl : ∀ p ∈ l, 0 < p := fun p hp => (htail_info p hp).2.2.2
  have hprimel : ∀ p ∈ l, Nat.Prime p := fun p hp => (htail_info p hp).2.2.1
  have hge21 : ∀ p ∈ l, 21 ≤ p := fun p hp => (htail_info p hp).1
  have hsort : l.Pairwise (· < ·) :=
    (List.pairwise_map (f := Prod.fst)).mpr
      (order.2.sublist (List.sublist_append_right xs ys))
  have hndl : l.Nodup := hsort.imp (fun h => ne_of_lt h)
  intro n cap weird hprim
  have hn_eq : n = (xs.map fun x => x.1 ^ x.2).prod *
      (ys.map fun x => x.1 ^ x.2).prod := by
    unfold n
    rw [List.map_append, List.prod_append]
  have hnpos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos
      (prod_pow_pos xs (fun x hx => order.1 x (List.mem_append_left ys hx)))
      (prod_pow_pos ys (fun x hx => order.1 x (List.mem_append_right xs hx)))
  have hD0l_dvd : 3656037 * l.prod ∣ n := by
    rw [hn_eq]
    exact Nat.mul_dvd_mul hD0dvd htail_dvd
  have hLpos : 0 < l.prod := List.prod_pos (fun p hp => hposl p hp)
  have hD0l_le : 3656037 * l.prod ≤ n := Nat.le_of_dvd hnpos hD0l_dvd
  have hD0l_lt : 3656037 * l.prod < 10^21 := lt_of_le_of_lt hD0l_le cap
  have hLbound : (l.prod : ℝ) < (231/2 : ℝ)^7 := by
    have hDLreal : (3656037 : ℝ) * (l.prod : ℝ) < (10 : ℝ)^21 := by
      exact_mod_cast hD0l_lt
    have hbig : (10 : ℝ)^21 < (3656037 : ℝ) * (231/2 : ℝ)^7 := by norm_num
    nlinarith
  have hratio : (35/33 : ℝ) ≤
      ((l.map (fun p : Nat => p + 1)).prod : ℝ) / (l.prod : ℝ) :=
    tail_ratio_lower l hlenl hndl hposl hLbound
  let Q : Nat := (l.map (fun p : Nat => p + 1)).prod
  let d : Nat := 522291 * l.prod
  have hD1dvd : 522291 ∣ (xs.map fun x => x.1 ^ x.2).prod :=
    dvd_trans (by decide) hD0dvd
  have hd_dvd : d ∣ n := by
    rw [hn_eq]
    exact Nat.mul_dvd_mul hD1dvd htail_dvd
  have hd_lt : d < n := by
    have hlt : d < 3656037 * l.prod := by
      unfold d
      exact Nat.mul_lt_mul_of_pos_right (by norm_num) hLpos
    omega
  have hd_mem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩
  let baseSlots : List (Nat × Nat) := [(3,1),(7,2),(11,1),(17,1),(19,1)]
  let tailSlots : List (Nat × Nat) := l.map (fun p => (p,1))
  let allSlots : List (Nat × Nat) := baseSlots ++ tailSlots
  have hprod_d : prodPow allSlots = d := by
    simp [prodPow, allSlots, baseSlots, tailSlots, d, List.map_map, Function.comp_def]
    ring
  have hprime_all : ∀ x ∈ allSlots, x.1.Prime := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp [baseSlots] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact hprimel p hp
  have hnd_all : (allSlots.map Prod.fst).Nodup := by
    have hxs : slotData.map Prod.fst = xs.map Prod.fst := forall₂_fsts hx'
    have hmap : allSlots.map Prod.fst = (xs ++ ys).map Prod.fst := by
      calc
        allSlots.map Prod.fst = baseSlots.map Prod.fst ++ tailSlots.map Prod.fst := by
          simp [allSlots, List.map_append]
        _ = slotData.map Prod.fst ++ ys.map Prod.fst := by
          simp [baseSlots, tailSlots, slotData, l]
        _ = xs.map Prod.fst ++ ys.map Prod.fst := by rw [hxs]
        _ = (xs ++ ys).map Prod.fst := by rw [List.map_append]
    rw [hmap]
    have hpair : ((xs ++ ys).map Prod.fst).Pairwise (· < ·) :=
      (List.pairwise_map (f := Prod.fst)).mpr order.2
    exact hpair.imp (fun h => ne_of_lt h)
  have hsig_d : ArithmeticFunction.sigma 1 d = 984960 * Q := by
    have hsig := sigma_prod_pow_list allSlots hprime_all hnd_all
    have hgeom : geomProd allSlots = 984960 * Q := by
      have hb : geomProd baseSlots = 984960 := by
        norm_num [geomProd, baseSlots, Finset.sum_range_succ]
      have ht : geomProd tailSlots = Q := by
        dsimp [geomProd, tailSlots, Q]
        exact geom_tail l
      rw [show allSlots = baseSlots ++ tailSlots from rfl]
      simp only [geomProd, List.map_append, List.prod_append]
      rw [show (List.map (fun x : Nat × Nat => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i) baseSlots).prod = geomProd baseSlots from rfl,
        show (List.map (fun x : Nat × Nat => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i) tailSlots).prod = geomProd tailSlots from rfl,
        hb, ht]
    rw [← hprod_d, ← hgeom]
    exact hsig
  have hlposR : (0 : ℝ) < (l.prod : ℝ) := by exact_mod_cast hLpos
  have hratio' : (35/33 : ℝ) * (l.prod : ℝ) ≤ (Q : ℝ) := by
    have := (le_div_iff₀ hlposR).mp hratio
    simpa [Q, mul_comm] using this
  have hsig_gt : (2 * d : ℝ) < (ArithmeticFunction.sigma 1 d : ℝ) := by
    have hdcast : (d : ℝ) = 522291 * (l.prod : ℝ) := by
      simp [d]
    rw [hsig_d, hdcast, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [hratio', hlposR]
  have hsig_gt_nat : 2 * d < ArithmeticFunction.sigma 1 d := by
    exact_mod_cast hsig_gt
  have hab : Nat.Abundant d := by
    unfold Nat.Abundant
    have hsigsum : ArithmeticFunction.sigma 1 d = ∑ i ∈ d.divisors, i :=
      ArithmeticFunction.sigma_one_apply d
    rw [hsigsum] at hsig_gt_nat
    have hsplit := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
    omega
  have hdef : d.Deficient := hprim d hd_mem
  unfold Nat.Deficient at hdef
  unfold Nat.Abundant at hab
  omega

