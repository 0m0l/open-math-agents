import OMAReductions.R_Erdos789_erdos_789_variants_sq_isBigO_R1_H2_R1
import Mathlib

/-!
Put `s = ⌊√|A|⌋`. A prime `s < p ≤ 4s` with at least `|A|/4`
nonmultiples gives a separating subset by the residue-class argument.
If such a prime has at most `16s` nonmultiples, induct on the multiples
of `p` and then adjoin any one nonmultiple. When all elements are
multiples of `p`, division by `p` decreases the sum of absolute values
while transporting the separating property back to `A`.

The remaining case has strictly between `16s` and `|A|/4` nonmultiples
for every prime in the window. We divide this range at `r^2 = |A|*s`,
where `r` is the nonmultiple count.
-/

namespace OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1_H2_R1_H1_R1

open scoped BigOperators

-- Residue-class proof adapted from https://github.com/lefttosolve2/open-math-agents/pull/231013
private theorem nonzero_residue_bound (A : Finset ℤ) (hA : 2 ≤ A.card) (p : ℕ)
    (hp : p.Prime) (hlo : Nat.sqrt A.card < p) (hhi : p ≤ 4 * Nat.sqrt A.card)
    (hmany : A.card ≤ 4 * (A.filter fun a : ℤ => (a : ZMod p) ≠ 0).card) :
    ∃ B ⊆ A, A.card ≤ 256 * B.card^2 ∧
      ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let s := Nat.sqrt A.card
  let good := A.filter fun a : ℤ => (a : ZMod p) ≠ 0
  let residues := Finset.univ.erase (0 : ZMod p)
  let fiber (r : ZMod p) := good.filter fun a : ℤ => (a : ZMod p) = r
  have hrne : residues.Nonempty :=
    ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩⟩
  obtain ⟨r, hr, hmax⟩ := residues.exists_max_image (fun z => (fiber z).card) hrne
  have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
  have hmap (a : ℤ) (ha : a ∈ good) : (a : ZMod p) ∈ residues :=
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha).2, Finset.mem_univ _⟩
  have hcnt : good.card ≤ (fiber r).card * residues.card :=
    Finset.card_le_mul_card_image_of_maps_to hmap (fiber r).card hmax
  have hcRes : residues.card ≤ p := by
    calc
      residues.card ≤ (Finset.univ : Finset (ZMod p)).card :=
        Finset.card_le_card (Finset.erase_subset _ _)
      _ = p := by simp [ZMod.card]
  have hbound : A.card ≤ 4 * p * (fiber r).card := by
    calc
      A.card ≤ 4 * good.card := hmany
      _ ≤ 4 * ((fiber r).card * residues.card) := Nat.mul_le_mul_left 4 hcnt
      _ ≤ 4 * ((fiber r).card * p) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (fiber r).card hcRes)
      _ = 4 * p * (fiber r).card := by ring
  obtain ⟨B, hBsub, hBcard⟩ := (fiber r).exists_subset_card_eq
    (Nat.min_le_right (p - 1) (fiber r).card)
  have hBloc : B ⊆ A := hBsub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hBlt : B.card < p := by
    rw [hBcard]
    have h := Nat.min_le_left (p - 1) (fiber r).card
    have hpos := hp.pos
    omega
  have hspos : 0 < s := by
    have h := Nat.le_sqrt.mpr (show 1 * 1 ≤ A.card by omega)
    change 1 ≤ s at h
    omega
  have hs2 : s^2 ≤ A.card := Nat.sqrt_le' _
  have hsup : A.card < (s+1)^2 := Nat.lt_succ_sqrt' _
  have hsize : A.card ≤ 256 * B.card^2 := by
    by_cases hcut : (fiber r).card ≤ p - 1
    · rw [min_eq_right hcut] at hBcard
      rw [← hBcard] at hbound
      have hhi' : p ≤ 4 * s := hhi
      have hn : A.card ≤ 16 * s * B.card := calc
        A.card ≤ 4 * p * B.card := hbound
        _ ≤ 4 * (4 * s) * B.card := Nat.mul_le_mul_right B.card (Nat.mul_le_mul_left 4 hhi')
        _ = 16 * s * B.card := by ring
      have hsB : s ≤ 16 * B.card := by
        apply Nat.le_of_mul_le_mul_left _ hspos
        calc
          s * s = s^2 := by ring
          _ ≤ A.card := hs2
          _ ≤ 16 * s * B.card := hn
          _ = s * (16 * B.card) := by ring
      calc
        A.card ≤ 16 * s * B.card := hn
        _ ≤ 16 * (16 * B.card) * B.card :=
          Nat.mul_le_mul_right B.card (Nat.mul_le_mul_left 16 hsB)
        _ = 256 * B.card^2 := by ring
    · have hpc : p - 1 ≤ (fiber r).card := by omega
      rw [min_eq_left hpc] at hBcard
      have hlo' : s < p := hlo
      have hsB : s ≤ B.card := by omega
      have hmul := Nat.mul_le_mul (show s+1 ≤ 2 * B.card by omega)
        (show s+1 ≤ 2 * B.card by omega)
      calc
        A.card ≤ (s+1)^2 := hsup.le
        _ ≤ (2 * B.card)^2 := by simpa only [pow_two] using hmul
        _ = 4 * B.card^2 := by ring
        _ ≤ 256 * B.card^2 := Nat.mul_le_mul_right _ (by decide)
  have hconst (T : Finset ℤ) (hT : T ⊆ B) :
      (∑ a ∈ T, (a : ZMod p)) = (T.card : ZMod p) * r := by
    calc
      _ = ∑ _ ∈ T, r := Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp (hBsub (hT ha))).2
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨B, hBloc, hsize, ?_⟩
  intro T hT S hS _ heq
  have hcast : (∑ a ∈ T, (a : ZMod p)) = ∑ b ∈ S, (b : ZMod p) := by
    have h := congrArg (Int.castRingHom (ZMod p)) heq
    simp only [map_sum] at h
    simpa only [Int.coe_castRingHom] using h
  rw [hconst T hT, hconst S hS] at hcast
  have hcards : (T.card : ZMod p) = (S.card : ZMod p) := mul_right_cancel₀ hr0 hcast
  simpa only [ZMod.val_natCast_of_lt ((Finset.card_le_card hT).trans_lt hBlt),
    ZMod.val_natCast_of_lt ((Finset.card_le_card hS).trans_lt hBlt)] using
    congrArg ZMod.val hcards

private theorem has_nonzero (A : Finset ℤ) (hA : 2 ≤ A.card) : ∃ a ∈ A, a ≠ 0 := by
  classical
  by_contra! h
  have hsub : A ⊆ ({0} : Finset ℤ) := by
    intro a ha
    simpa using h a ha
  have hbad := Finset.card_le_card hsub
  simp at hbad
  omega

private theorem singleton_witness (K : ℕ) (A : Finset ℤ) (hA : 2 ≤ A.card)
    (hsize : A.card ≤ K) :
    ∃ B ⊆ A, A.card ≤ K * B.card^2 ∧
      ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  classical
  obtain ⟨a, ha, ha0⟩ := has_nonzero A hA
  refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, by simpa using hsize, ?_⟩
  intro T hT S hS _ heq
  rcases Finset.subset_singleton_iff.mp hT with rfl | rfl <;>
    rcases Finset.subset_singleton_iff.mp hS with rfl | rfl <;> simp_all

private theorem append_nonmultiple {p : ℕ} {a : ℤ} {B : Finset ℤ}
    (ha : (a : ZMod p) ≠ 0) (hB : ∀ b ∈ B, (b : ZMod p) = 0)
    (hsep : ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) : ∀ T ⊆ insert a B, ∀ S ⊆ insert a B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  classical
  have hBsubset (C : Finset ℤ) (hC : C ⊆ insert a B) (haC : a ∉ C) : C ⊆ B := by
    intro c hc
    exact (Finset.mem_insert.mp (hC hc)).resolve_left fun e => haC (e ▸ hc)
  have hsum_zero (C : Finset ℤ) (hC : C ⊆ B) : (∑ c ∈ C, (c : ZMod p)) = 0 :=
    Finset.sum_eq_zero fun c hc => hB c (hC hc)
  have hsum (C : Finset ℤ) (hC : C ⊆ insert a B) :
      (∑ c ∈ C, (c : ZMod p)) = if a ∈ C then (a : ZMod p) else 0 := by
    by_cases haC : a ∈ C
    · have hsmall : C.erase a ⊆ B :=
        hBsubset _ ((Finset.erase_subset _ _).trans hC) (Finset.notMem_erase _ _)
      rw [← Finset.sum_erase_add C (fun c : ℤ => (c : ZMod p)) haC,
        hsum_zero _ hsmall, zero_add, if_pos haC]
    · rw [if_neg haC, hsum_zero _ (hBsubset _ hC haC)]
  intro T hT S hS hd heq
  have hcast : (∑ t ∈ T, (t : ZMod p)) = ∑ u ∈ S, (u : ZMod p) := by
    have h := congrArg (Int.castRingHom (ZMod p)) heq
    simp only [map_sum] at h
    simpa only [Int.coe_castRingHom] using h
  rw [hsum T hT, hsum S hS] at hcast
  have haT : a ∉ T := by
    intro h
    have haS := Finset.disjoint_left.mp hd h
    rw [if_pos h, if_neg haS] at hcast
    exact ha hcast
  have haS : a ∉ S := by
    intro h
    rw [if_neg haT, if_pos h] at hcast
    exact ha hcast.symm
  exact hsep T (hBsubset _ hT haT) S (hBsubset _ hS haS) hd heq

/-- One added element absorbs up to `16⌊√n⌋` discarded elements. -/
private theorem absorb_exceptions {K n m b : ℕ} (hK : 256 ≤ K) (hn : 256 < n)
    (hm : n ≤ m + 16 * Nat.sqrt n) (hb : m ≤ K * b^2) : n ≤ K * (b+1)^2 := by
  let s := Nat.sqrt n
  let t := s - 16
  have hs : 16 ≤ s := Nat.le_sqrt.mpr (by omega : 16 * 16 ≤ n)
  have ht : t + 16 = s := by dsimp only [t]; omega
  have hsq : s^2 ≤ n := Nat.sqrt_le' n
  have hmargin : t^2+16*s ≤ s^2 := by rw [← ht]; nlinarith
  have ht2 : t^2 ≤ m := by change n ≤ m+16*s at hm; omega
  have hKK : 256*K ≤ K*K := Nat.mul_le_mul_right K hK
  have hpow : (16*t)^2 ≤ (K*b)^2 := calc
    _ = 256*t^2 := by ring
    _ ≤ 256*(K*b^2) := Nat.mul_le_mul_left 256 (ht2.trans hb)
    _ = (256*K)*b^2 := by ring
    _ ≤ (K*K)*b^2 := Nat.mul_le_mul_right _ hKK
    _ = _ := by ring
  have htb : 16*t ≤ K*b := by
    by_contra! he
    have hl := Nat.mul_self_lt_mul_self_iff.mpr he
    exact (not_lt_of_ge hpow) (by simpa only [pow_two] using hl)
  have hsB : 16*s ≤ K*(2*b+1) := calc
    _ = 16*t+256 := by omega
    _ ≤ K*b+K := Nat.add_le_add htb hK
    _ ≤ _ := by
      rw [mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left K (show b ≤ 2*b by omega)) K
  calc
    n ≤ m + 16*s := hm
    _ ≤ K*b^2 + K*(2*b+1) := Nat.add_le_add hb hsB
    _ = _ := by ring

private theorem scale_witness {K : ℕ} {A A' : Finset ℤ} {q : ℤ} (hq : q ≠ 0)
    (f : ℤ ↪ ℤ) (hf : ∀ a, f a = a*q) (hA : A'.map f = A)
    (h : ∃ B ⊆ A', A'.card ≤ K * B.card^2 ∧
      ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) :
    ∃ B ⊆ A, A.card ≤ K * B.card^2 ∧
      ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  classical
  obtain ⟨B, hB, hsize, hsep⟩ := h
  have hcard : A.card = A'.card := by rw [← hA, Finset.card_map]
  have hsub : B.map f ⊆ A := by rw [← hA]; exact (Finset.map_subset_map (f := f)).mpr hB
  refine ⟨B.map f, hsub, by simpa only [hcard, Finset.card_map] using hsize, ?_⟩
  intro T hT S hS hd heq
  have horig (C : Finset ℤ) (hC : C ⊆ B.map f) :
      ∃ D ⊆ B, D.map f = C := by
    have hh : C ∈ (B.image f).powerset := by
      rw [← Finset.map_eq_image f B]
      exact Finset.mem_powerset.mpr hC
    obtain ⟨D, hD, hDC⟩ := (Finset.image_surjOn_powerset (s := B) (f := f)) hh
    exact ⟨D, Finset.mem_powerset.mp hD, (Finset.map_eq_image f D).trans hDC⟩
  obtain ⟨T0, hT0, rfl⟩ := horig T hT
  obtain ⟨S0, hS0, rfl⟩ := horig S hS
  have hs (D : Finset ℤ) : (∑ a ∈ D.map f, a) = (∑ a ∈ D, a)*q := by
    rw [Finset.sum_map, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => hf a
  rw [hs, hs] at heq
  simpa only [Finset.card_map] using
    hsep T0 hT0 S0 hS0 ((Finset.disjoint_map f).mp hd) (mul_right_cancel₀ hq heq)

private theorem divide_cost (A : Finset ℤ) (hA : 2 ≤ A.card) (p : ℕ) (hp : 1 < p)
    (hz : ∀ a ∈ A, (a : ZMod p) = 0) :
    ∃ A' : Finset ℤ, A'.card = A.card ∧
      (∑ a ∈ A', a.natAbs) < (∑ a ∈ A, a.natAbs) ∧
      ∀ K, (∃ B ⊆ A', A'.card ≤ K * B.card^2 ∧
        ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) →
      ∃ B ⊆ A, A.card ≤ K * B.card^2 ∧
        ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  classical
  let A' := A.image fun a : ℤ => a / (p : ℤ)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  let f : ℤ ↪ ℤ := ⟨fun a => a * (p : ℤ), fun _ _ he => mul_right_cancel₀ hp0 he⟩
  have hquot (a : ℤ) (ha : a ∈ A) : a / (p : ℤ) * (p : ℤ) = a :=
    Int.ediv_mul_cancel ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (hz a ha))
  have hmap : A'.map f = A := by
    ext a
    constructor
    · intro ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      change x / (p : ℤ) * (p : ℤ) ∈ A
      rwa [hquot x hx]
    · intro ha
      exact Finset.mem_map.mpr ⟨a/(p : ℤ), Finset.mem_image.mpr ⟨a, ha, rfl⟩, hquot a ha⟩
  have hcard : A'.card = A.card := by rw [← hmap, Finset.card_map]
  have hsum : (∑ a ∈ A, a.natAbs) = p * (∑ a ∈ A', a.natAbs) := by
    rw [← hmap, Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change (a*(p : ℤ)).natAbs = p * a.natAbs
    rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  obtain ⟨a, ha, ha0⟩ := has_nonzero A' (hcard.symm ▸ hA)
  have hpos : 0 < ∑ a ∈ A', a.natAbs :=
    (Int.natAbs_pos.mpr ha0).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha)
  refine ⟨A', hcard, ?_, ?_⟩
  · rw [hsum]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp hpos
  · intro K h
    exact scale_witness hp0 f (fun _ => rfl) hmap h

private theorem lift_middle (K : ℕ) (hK : 256 ≤ K)
    (hmiddle : ∀ A : Finset ℤ, 2 ≤ A.card →
      let s := Nat.sqrt A.card
      let r (p : ℕ) := (A.filter fun a : ℤ => (a : ZMod p) ≠ 0).card
      (∀ p : ℕ, p.Prime → s < p → p ≤ 4*s → 4*r p < A.card) →
      (∀ p : ℕ, p.Prime → s < p → p ≤ 4*s → 16*s < r p) →
      ∃ B ⊆ A, A.card ≤ K*B.card^2 ∧
        ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) :
    ∀ A : Finset ℤ, 2 ≤ A.card → ∃ B ⊆ A, A.card ≤ K*B.card^2 ∧
      ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
  classical
  let cost (A : Finset ℤ) := A.card + ∑ a ∈ A, a.natAbs
  have haux : ∀ w : ℕ, ∀ A : Finset ℤ, cost A = w → 2 ≤ A.card →
      ∃ B ⊆ A, A.card ≤ K*B.card^2 ∧
        ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro A hw hA
      by_cases hsmall : A.card ≤ K
      · exact singleton_witness K A hA hsmall
      let s := Nat.sqrt A.card
      let E (p : ℕ) := A.filter fun a : ℤ => (a : ZMod p) ≠ 0
      by_cases hgood : ∃ p : ℕ, p.Prime ∧ s < p ∧ p ≤ 4*s ∧ A.card ≤ 4*(E p).card
      · obtain ⟨p,hp,hplo,hphi,hpcount⟩ := hgood
        obtain ⟨B,hB,hsize,hsep⟩ := nonzero_residue_bound A hA p hp hplo hphi hpcount
        exact ⟨B,hB,hsize.trans (Nat.mul_le_mul_right _ hK),hsep⟩
      have hbad (p : ℕ) (hp : p.Prime) (hl : s < p) (hu : p ≤ 4*s) :
          4*(E p).card < A.card := lt_of_not_ge fun hc => hgood ⟨p,hp,hl,hu,hc⟩
      by_cases hrare : ∃ p : ℕ, p.Prime ∧ s < p ∧ p ≤ 4*s ∧ (E p).card ≤ 16*s
      · obtain ⟨p,hp,hlo,hhi,hE⟩ := hrare
        let A0 := A.filter fun a : ℤ => (a : ZMod p) = 0
        have hAsplit : A0.card + (E p).card = A.card := by
          simpa only [A0,E] using
            Finset.card_filter_add_card_filter_not (s := A) (fun a : ℤ => (a : ZMod p) = 0)
        by_cases hEmpty : E p = ∅
        · have hz (a : ℤ) (ha : a ∈ A) : (a : ZMod p) = 0 := by
            by_contra hc
            have he : a ∈ E p := Finset.mem_filter.mpr ⟨ha,hc⟩
            simpa [hEmpty] using he
          obtain ⟨A',hc,hh,htransport⟩ := divide_cost A hA p hp.one_lt hz
          have hlt : cost A' < w := by
            rw [← hw]
            dsimp only [cost]
            omega
          exact htransport K (ih (cost A') hlt A' rfl (hc.symm ▸ hA))
        · obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
          have haN : (a : ZMod p) ≠ 0 := (Finset.mem_filter.mp ha).2
          have haA : a ∈ A := (Finset.mem_filter.mp ha).1
          have hEpos : 0 < (E p).card := Finset.card_pos.mpr ⟨a,ha⟩
          have hsub : A0 ⊆ A := Finset.filter_subset _ _
          have hcost : cost A0 < w := by
            have hsum : (∑ b ∈ A0, b.natAbs) ≤ ∑ b ∈ A, b.natAbs :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
            rw [← hw]
            dsimp only [cost]
            omega
          have hn : 256 < A.card := by omega
          have hA0large : 2 ≤ A0.card := by have hm := hbad p hp hlo hhi; omega
          obtain ⟨B,hB,hsize,hsep⟩ := ih (cost A0) hcost A0 rfl hA0large
          have hzero (b : ℤ) (hb : b ∈ B) : (b : ZMod p) = 0 := (Finset.mem_filter.mp (hB hb)).2
          have haB : a ∉ B := fun h => haN (hzero a h)
          refine ⟨insert a B, Finset.insert_subset_iff.mpr ⟨haA,hB.trans hsub⟩, ?_,
            append_nonmultiple haN hzero hsep⟩
          rw [Finset.card_insert_of_notMem haB]
          exact absorb_exceptions hK hn (m := A0.card) (by change A.card ≤ A0.card+16*s; omega) hsize
      · have hmore (p : ℕ) (hp : p.Prime) (hl : s < p) (hu : p ≤ 4*s) :
            16*s < (E p).card := lt_of_not_ge fun hc => hrare ⟨p,hp,hl,hu,hc⟩
        exact hmiddle A hA hbad hmore
  exact fun A hA => haux (cost A) A rfl hA

/-- Some prime in the remaining range has exception count at most the three-quarter scale. -/
def H1 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ A : Finset ℤ, 2 ≤ A.card →
    let s := Nat.sqrt A.card
    let r (p : ℕ) := (A.filter fun a : ℤ => (a : ZMod p) ≠ 0).card
    (∀ p : ℕ, p.Prime → s < p → p ≤ 4*s → 4*r p < A.card) →
    (∀ p : ℕ, p.Prime → s < p → p ≤ 4*s → 16*s < r p) →
    (∃ p : ℕ, p.Prime ∧ s < p ∧ p ≤ 4*s ∧ (r p)^2 ≤ A.card*s) →
    ∃ B ⊆ A, A.card ≤ K*B.card^2 ∧
      ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

/-- Every prime in the remaining range has exception count beyond the three-quarter scale. -/
def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ A : Finset ℤ, 2 ≤ A.card →
    let s := Nat.sqrt A.card
    let r (p : ℕ) := (A.filter fun a : ℤ => (a : ZMod p) ≠ 0).card
    (∀ p : ℕ, p.Prime → s < p → p ≤ 4*s → 4*r p < A.card) →
    (∀ p : ℕ, p.Prime → s < p → p ≤ 4*s → 16*s < r p) →
    (∀ p : ℕ, p.Prime → s < p → p ≤ 4*s → A.card*s < (r p)^2) →
    ∃ B ⊆ A, A.card ≤ K*B.card^2 ∧
      ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

theorem main : H1 → H2 → OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1_H2_R1.H1 := by
  classical
  rintro ⟨K1,_,h1⟩ ⟨K2,_,h2⟩
  let K := max 256 (max K1 K2)
  have hK : 256 ≤ K := le_max_left _ _
  have h K' (h' : K' ≤ K) {A : Finset ℤ}
      (h0 : ∃ B ⊆ A, A.card ≤ K'*B.card^2 ∧
        ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) :
      ∃ B ⊆ A, A.card ≤ K*B.card^2 ∧
        ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card := by
    obtain ⟨B,hB,hsize,hsep⟩ := h0
    exact ⟨B,hB,hsize.trans (Nat.mul_le_mul_right _ h'),hsep⟩
  refine ⟨K,by omega,?_⟩
  intro A hA _ _
  apply lift_middle K hK ?_ A hA
  intro X hX hupper hlower
  let s := Nat.sqrt X.card
  let r (p : ℕ) := (X.filter fun a : ℤ => (a : ZMod p) ≠ 0).card
  by_cases hm : ∃ p : ℕ, p.Prime ∧ s < p ∧ p ≤ 4*s ∧ (r p)^2 ≤ X.card*s
  · exact h K1 ((le_max_left _ _).trans (le_max_right _ _)) (h1 X hX hupper hlower hm)
  · have hs (p : ℕ) (hp : p.Prime) (hlo : s < p) (hhi : p ≤ 4*s) : X.card*s < (r p)^2 :=
      lt_of_not_ge fun hh => hm ⟨p,hp,hlo,hhi,hh⟩
    exact h K2 ((le_max_right _ _).trans (le_max_right _ _)) (h2 X hX hupper hlower hs)

end OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1_H2_R1_H1_R1

