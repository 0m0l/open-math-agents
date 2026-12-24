import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R1_H1_R1

-- Credit: @zy32tang
/-
A higher prime power x on either side determines b by its residue modulo 6.
Write x = t² or x = p t². In the latter case t is a positive power of p,
so its least prime factor recovers p. In either case t is 1 or 5 modulo 6,
hence t / 3 determines t. The two ranges of codes together have size < √k.
-/

namespace LemoineCodes

private def unpack (j : ℕ) := 3 * j + if j % 2 = 0 then 1 else 2

private def recover (k x : ℕ) :=
  if x % 6 = 1 then (x - 1) / 6 else (k - (x + 1) / 6) / 2

private lemma units {x t : ℕ} (hx : x % 6 = 1 ∨ x % 6 = 5) (ht : t ∣ x) :
    t % 6 = 1 ∨ t % 6 = 5 := by
  have h₂ : ¬ 2 ∣ t := fun h => (show ¬ 2 ∣ x by omega) (h.trans ht)
  have h₃ : ¬ 3 ∣ t := fun h => (show ¬ 3 ∣ x by omega) (h.trans ht)
  omega

/-- Cover the exceptional indices by the images of two short intervals. -/
private lemma encode {k b p e : ℕ} (hb : b ∈ Finset.Icc 2 ((k - 2) / 2))
    (hp : p.Prime) (he : 2 ≤ e)
    (side : p ^ e = 6 * b + 1 ∨ p ^ e = 6 * (k - 2 * b) - 1) :
    b ∈ (Finset.Icc 1 (7 * (k.sqrt + 1) / 12)).image (fun j => recover k (unpack j ^ 2)) ∪
      (Finset.Icc 1 (11 * (k.sqrt + 1) / 30)).image
        (fun j => recover k ((unpack j).minFac * unpack j ^ 2)) := by
  obtain ⟨_, hb⟩ := Finset.mem_Icc.mp hb
  have residue : p ^ e % 6 = 1 ∨ p ^ e % 6 = 5 := by omega
  have back : recover k (p ^ e) = b := by
    unfold recover
    split <;> omega
  have hp5 : 5 ≤ p := by
    have := units residue (dvd_pow_self p (by omega : e ≠ 0))
    have := hp.two_le
    omega
  let r := e / 2
  let t := p ^ r
  have hr : 0 < r := by unfold r; omega
  have ht : 5 ≤ t := hp5.trans (Nat.le_self_pow hr.ne' p)
  have htmod : t % 6 = 1 ∨ t % 6 = 5 :=
    units residue (pow_dvd_pow p (show r ≤ e by unfold r; omega))
  have code : unpack (t / 3) = t := by unfold unpack; split <;> omega
  have hs : k < (k.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' k
  by_cases even : e = r * 2
  · have sq : p ^ e = t ^ 2 := by rw [even, pow_mul]
    have one : t ^ 2 % 6 = 1 := by
      rw [pow_two, Nat.mul_mod]
      rcases htmod with h | h <;> rw [h]
    have size : t ^ 2 ≤ 3 * k := by omega
    have bound : 4 * t < 7 * (k.sqrt + 1) := by
      by_contra! h
      nlinarith only [size, hs, Nat.pow_le_pow_left h 2]
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨t / 3, Finset.mem_Icc.mpr (by omega),
      by rw [code, ← sq, back]⟩
  · have odd : e = r * 2 + 1 := by unfold r at *; omega
    have fac : p ^ e = p * t ^ 2 := by rw [odd, pow_succ', pow_mul]
    have size : 5 * t ^ 2 ≤ 6 * k :=
      (Nat.mul_le_mul_right _ hp5).trans (by omega)
    have bound : 10 * t < 11 * (k.sqrt + 1) := by
      by_contra! h
      nlinarith only [size, hs, Nat.pow_le_pow_left h 2]
    have least : t.minFac = p := hp.pow_minFac hr.ne'
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨t / 3, Finset.mem_Icc.mpr (by omega),
      by rw [code, least, ← fac, back]⟩

end LemoineCodes

open LemoineCodes
open scoped Classical

theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro k hk pp A
  let E := Finset.Icc 1 (7 * (k.sqrt + 1) / 12)
  let O := Finset.Icc 1 (11 * (k.sqrt + 1) / 30)
  let F := E.image (fun j => recover k (unpack j ^ 2))
  let G := O.image (fun j => recover k ((unpack j).minFac * unpack j ^ 2))
  have count : (F ∪ G).card < k.sqrt := by
    have large : 40 ≤ k.sqrt := Nat.le_sqrt.mpr (by omega)
    apply lt_of_le_of_lt (Finset.card_union_le F G)
    apply lt_of_le_of_lt (Nat.add_le_add
      (show F.card ≤ E.card from Finset.card_image_le)
      (show G.card ≤ O.card from Finset.card_image_le))
    simp only [E, O, Nat.card_Icc]
    omega
  apply lt_of_le_of_lt (Finset.card_le_card ?_) count
  intro b hb
  obtain ⟨ha, bad⟩ := Finset.mem_filter.mp hb
  obtain ⟨range, ⟨p, i, hp, hi, eqp⟩, ⟨q, j, hq, hj, eqq⟩⟩ := Finset.mem_filter.mp ha
  by_cases first : i = 1
  · have second : j ≠ 1 := by
      rintro rfl
      rw [first, pow_one] at eqp
      rw [pow_one] at eqq
      exact bad ⟨eqp ▸ hp, eqq ▸ hq⟩
    exact encode range hq (show 2 ≤ j by omega) (.inr eqq)
  · exact encode range hp (show 2 ≤ i by omega) (.inl eqp)
