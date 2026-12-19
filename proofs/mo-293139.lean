import OMAStatements.S_mo_293139

open OMA.S_mo_293139
open scoped BigOperators

namespace OMA.P_mo_293139

lemma box_iff (s R : ℕ) (y : Vec s) :
    (∃ z : Box s R, decode z = y) ↔ ∀ i, |y i| ≤ (R : ℤ) := by
  constructor
  · rintro ⟨z, rfl⟩ i
    have h := (z i).isLt
    simp only [decode, abs_le]
    constructor <;> omega
  · intro h
    have hb (i) := abs_le.mp (h i)
    let z : Box s R := fun i => ⟨(y i + (R : ℤ)).toNat, by have := hb i; omega⟩
    refine ⟨z, funext fun i => ?_⟩
    have := hb i
    change (((y i + (R : ℤ)).toNat : ℕ) : ℤ) - (R : ℤ) = y i
    omega

lemma decode_inj {s R : ℕ} : Function.Injective (@decode s R) := by
  intro u v h
  funext i
  apply Fin.ext
  have hh := congrFun h i
  simp only [decode] at hh
  omega

lemma nonzero_coord {s : ℕ} {y : Vec s} (h : y ≠ 0) : ∃ i, y i ≠ 0 := by
  by_contra! hn
  exact h (funext hn)

lemma primitive_ne {s : ℕ} {y : Vec s} (h : primitive y) : y ≠ 0 := by
  intro e
  subst y
  have := h 2 (by simp)
  omega

lemma mem_lat {s : ℕ} (x y : Vec s) :
    x ∈ cubicLattice y ↔ ∑ i, x i * (y i)^3 = 0 := Iff.rfl

lemma box_card (s R : ℕ) : Fintype.card (Box s R) = BoxBound s R := by
  simp [BoxBound, Box, Fintype.card_pi]

lemma count_short (n Y T : ℕ) :
    (shortLattices (n+1) Y T).card ≤ BoxBound (n+1) T * BoxBound n Y := by
  classical
  let A : Finset (Box (n+1) T) := Finset.univ.filter fun x => decode x ≠ 0
  let B (x : Box (n+1) T) : Finset (Box (n+1) Y) :=
    Finset.univ.filter fun y => decode x ∈ cubicLattice (decode y)
  have hc (x) (hx : x ∈ A) : (B x).card ≤ BoxBound n Y := by
    obtain ⟨p, hp⟩ := nonzero_coord (Finset.mem_filter.mp hx).2
    rw [← box_card, ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun y : Box (n+1) Y => fun i : Fin n => y (p.succAbove i))
    · simp
    · intro u hu v hv e
      have he (i : Fin (n+1)) (hi : i ≠ p) : u i = v i := by
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        exact congrFun e j
      have hu' := (mem_lat _ _).mp (Finset.mem_filter.mp hu).2
      have hv' := (mem_lat _ _).mp (Finset.mem_filter.mp hv).2
      have hs : ∑ i ∈ Finset.univ.erase p, decode x i * (decode u i)^3 =
          ∑ i ∈ Finset.univ.erase p, decode x i * (decode v i)^3 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [decode, he i (Finset.mem_erase.mp hi).1]
      have hsu := Finset.sum_erase_add Finset.univ (fun i => decode x i * (decode u i)^3) (Finset.mem_univ p)
      have hsv := Finset.sum_erase_add Finset.univ (fun i => decode x i * (decode v i)^3) (Finset.mem_univ p)
      have hm : decode x p * (decode u p)^3 = decode x p * (decode v p)^3 := by linarith
      have hpow := mul_left_cancel₀ hp hm
      have hcoord : decode u p = decode v p := (Odd.pow_injective (by decide : Odd 3)) hpow
      funext i
      by_cases hi : i = p
      · subst i
        apply Fin.ext
        simp only [decode] at hcoord
        omega
      · exact he i hi
  calc
    _ ≤ (A.biUnion B).card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨x, hx, hx'⟩ := (Finset.mem_filter.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨x, by simp [A, hx], by simp [B, hx']⟩
    _ ≤ ∑ x ∈ A, (B x).card := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ A, BoxBound n Y := Finset.sum_le_sum hc
    _ ≤ _ := by
      simp only [Finset.sum_const, smul_eq_mul]
      apply Nat.mul_le_mul_right
      exact (Finset.card_le_univ A).trans_eq (box_card _ _)

lemma radii_nonempty {n k : ℕ} (y : Vec (n+1)) (hy : y ≠ 0) (hk : k ≤ n) :
    (admissibleRadii y k).Nonempty := by
  classical
  obtain ⟨p, hp⟩ := nonzero_coord hy
  let e (j : Fin k) : Fin (n+1) := p.succAbove (Fin.castLE hk j)
  have hei : Function.Injective e := Fin.succAbove_right_injective.comp (Fin.castLE_injective hk)
  have hep (j : Fin k) : e j ≠ p := Fin.succAbove_ne _ _
  let v (j : Fin k) (i : Fin (n+1)) : ℤ :=
    (if i = e j then (y p)^3 else 0) - (if i = p then (y (e j))^3 else 0)
  let r : ℝ := 1 + ∑ j : Fin k, squaredLength (v j)
  have hr : 1 ≤ r := by
    have hn : 0 ≤ ∑ j : Fin k, squaredLength (v j) := Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun i _ => sq_nonneg _
    dsimp [r]
    linarith
  refine ⟨r, by linarith, ⟨v, ?_, ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hh := congrFun hg (e j)
    have hg' : ∑ l : Fin k, g l * (v l (e j) : ℝ) = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hh
    rw [Finset.sum_eq_single j] at hg'
    · have hj : v j (e j) = (y p)^3 := by simp [v, hep]
      rw [hj] at hg'
      exact (mul_eq_zero.mp hg').resolve_right (by exact_mod_cast pow_ne_zero 3 hp)
    · intro l _ hl
      have hh' : e j ≠ e l := fun h => hl (hei h).symm
      simp [v, hh', hep]
    · simp
  · intro j
    refine ⟨(mem_lat _ _).mpr ?_, ?_⟩
    · simp only [v, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
      simp [mul_comm]
    · have hl : squaredLength (v j) ≤ ∑ l : Fin k, squaredLength (v l) :=
        Finset.single_le_sum (f := fun l => squaredLength (v l))
          (fun l _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ j)
      dsimp [r] at *
      nlinarith

lemma radius_lower {s k : ℕ} {y : Vec s} {r : ℝ}
    (hk : 0 < k) (hr : r ∈ admissibleRadii y k) (R : ℕ)
    (h : ∀ x : Vec s, x ≠ 0 → x ∈ cubicLattice y → ∃ i, (R : ℤ) ≤ |x i|) :
    (R : ℝ) ≤ r := by
  obtain ⟨hn, v, hi, hv⟩ := hr
  let j : Fin k := ⟨0, hk⟩
  have hz : v j ≠ 0 := by
    intro e
    apply hi.ne_zero j
    funext i
    simp [e]
  obtain ⟨i, hii⟩ := h (v j) hz (hv j).1
  have hsq : ((v j i : ℤ) : ℝ)^2 ≤ squaredLength (v j) :=
    Finset.single_le_sum (f := fun i => ((v j i : ℤ) : ℝ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hc : (R : ℝ) ≤ |(v j i : ℝ)| := by exact_mod_cast hii
  have hnn := abs_nonneg (v j i : ℝ)
  have hs := (hv j).2
  by_contra! hlt
  have hp : r < |(v j i : ℝ)| := hlt.trans_le hc
  have hp' := mul_self_lt_mul_self hn hp
  rw [← sq, ← sq, sq_abs] at hp'
  linarith

lemma min_lower {n k : ℕ} (y : Vec (n+1)) (hy : y ≠ 0) (hk : 0 < k) (hk' : k ≤ n)
    (R : ℕ) (h : ∀ x : Vec (n+1), x ≠ 0 → x ∈ cubicLattice y → ∃ i, (R : ℤ) ≤ |x i|) :
    (R : ℝ) ≤ successiveMinimum y k := by
  apply le_csInf (radii_nonempty y hy hk')
  intro r hr
  exact radius_lower hk hr R h

lemma unit_lower {n k : ℕ} (y : Vec (n+1)) (hy : y ≠ 0) (hk : 0 < k) (hk' : k ≤ n) :
    1 ≤ successiveMinimum y k := by
  simpa using min_lower y hy hk hk' 1 (fun x hx _ => by
    obtain ⟨i, hi⟩ := nonzero_coord hx
    refine ⟨i, ?_⟩
    by_cases hn : x i < 0
    · rw [abs_of_neg hn]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega)

lemma notshort_lower {n k : ℕ} (y : Vec (n+1)) (hy : y ≠ 0) (hk : 0 < k) (hk' : k ≤ n)
    (T : ℕ) (hs : ¬hasShortVector T y) :
    ((T+1 : ℕ) : ℝ) ≤ successiveMinimum y k := by
  apply min_lower y hy hk hk' (T+1)
  intro x hx hl
  by_contra! hh
  have hb : ∀ i, |x i| ≤ (T : ℤ) := by intro i; have := hh i; omega
  obtain ⟨z, hz⟩ := (box_iff _ _ _).mpr hb
  exact hs ⟨z, hz ▸ hx, hz ▸ hl⟩

lemma prod_lower {d : ℕ} (y : Vec (d+2)) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ j : Fin d, b ≤ successiveMinimum y (j.val+1)) :
    b^d ≤ minimumProduct y := by
  unfold minimumProduct
  calc
    b^d = ∏ _ : Fin d, b := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => hb) (fun j _ => h j)

end OMA.P_mo_293139

open OMA.P_mo_293139

theorem OMA.solution : type_of% @OMA.S_mo_293139.main := by
  classical
  refine ⟨box_iff, ?_⟩
  intro d Y T hT
  have hcount := count_short (d+1) Y T
  refine ⟨hcount, ?_, ?_⟩
  · intro z hz hmin
    have hy := primitive_ne (Finset.mem_filter.mp hz).2
    apply Finset.mem_filter.mpr
    refine ⟨hz, ?_⟩
    by_contra hs
    have hh := notshort_lower (decode z) hy (by omega : 0 < 1) (by omega : 1 ≤ d+1) T hs
    push_cast at hh
    linarith
  · intro X hX
    let P := primitiveBox (d+2) Y
    let S := shortLattices (d+2) Y T
    let A : ℝ := 1 + X^d / (T : ℝ)^d
    have ht : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have ha : 0 ≤ A := by dsimp [A]; positivity
    have hsP : S ⊆ P := Finset.filter_subset _ _
    have hcP : P.card ≤ BoxBound (d+2) Y := (Finset.card_le_univ P).trans_eq (box_card _ _)
    have ht' : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hp (z) (hz : z ∈ P) : 1 ≤ minimumProduct (decode z) := by
      have hy := primitive_ne (Finset.mem_filter.mp hz).2
      simpa using prod_lower (decode z) 1 zero_le_one (fun j => unit_lower _ hy (by omega) (by omega))
    have hp2 (z) (hz : z ∈ P) (hs : z ∉ S) : (T : ℝ)^d ≤ minimumProduct (decode z) := by
      have hy := primitive_ne (Finset.mem_filter.mp hz).2
      have hns : ¬ hasShortVector T (decode z) := fun h => hs (Finset.mem_filter.mpr ⟨hz, h⟩)
      apply prod_lower _ _ ht.le
      intro j
      have hh := notshort_lower (decode z) hy (by omega : 0 < j.val+1) (by omega : j.val+1 ≤ d+1) T hns
      push_cast at hh
      linarith
    change (∑ z ∈ P, (1 + X^d / minimumProduct (decode z))) ≤ _
    calc
      _ ≤ ∑ z ∈ P, (A + if z ∈ S then X^d else 0) := by
        apply Finset.sum_le_sum
        intro z hz
        by_cases h : z ∈ S
        · rw [if_pos h]
          have hle := div_le_div_of_nonneg_left (pow_nonneg hX d) (by norm_num : (0 : ℝ) < 1) (hp z hz)
          rw [div_one] at hle
          dsimp [A]
          have : 0 ≤ X^d / (T : ℝ)^d := by positivity
          linarith
        · rw [if_neg h, add_zero]
          exact add_le_add_right (div_le_div_of_nonneg_left (pow_nonneg hX d) (pow_pos ht d) (hp2 z hz h)) _
      _ = (P.card : ℝ) * A + (S.card : ℝ) * X^d := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        have hfilter : P.filter (fun z => z ∈ S) = S := by ext z; simp; exact fun h => hsP h
        rw [hfilter]
        simp
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hcP) ha)
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (pow_nonneg hX d))
