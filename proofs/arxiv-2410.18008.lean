import OMAStatements.S_arxiv_2410_18008
import Mathlib

open Finset in
lemma OMA.P2410.sumcls (n : ℕ) (I Γ : Finset (Fin (n + 3))) (t : ℤ) :
    ∑ k ∈ Γ, (if k ∈ I then t + 1 else t) = ((Γ ∩ I).card : ℤ) + (Γ.card : ℤ) * t := by
  have : ∀ k ∈ Γ, (if k ∈ I then t + 1 else t) = t + (if k ∈ I then 1 else 0) := by
    intro k _; split_ifs <;> ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_boole,
    Finset.filter_mem_eq_inter, nsmul_eq_mul]
  ring

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18008.main := by
  intro n I Γ t hΓ
  have hc : (Γᶜ).card = 2 := by rw [Finset.card_compl, hΓ, Fintype.card_fin]; omega
  have key : ∀ J : Finset (Fin (n + 3)), ∀ t' : ℤ,
      (∀ i, (if i ∈ Γ then (if i ∈ I then t + 1 else t) - (((Γ ∩ I).card : ℤ) - I.card + 1)
        else (if i ∈ I then t + 1 else t)) = (if i ∈ J then t' + 1 else t')) →
      (I.card : ℤ) + ((n : ℤ) + 1) * t - 1 - ((n : ℤ) - 1) * (((Γ ∩ I).card : ℤ) - I.card + 1)
        = (J.card : ℤ) + ((n : ℤ) + 1) * t' - 1 →
      OMA.S_arxiv_2410_18008.cremona n Γ (OMA.S_arxiv_2410_18008.cls n I t)
        = OMA.S_arxiv_2410_18008.cls n J t' := by
    intro J t' h2 h1
    have ha : (∑ k ∈ Γ, (OMA.S_arxiv_2410_18008.cls n I t).2 k)
        - (OMA.S_arxiv_2410_18008.cls n I t).1 = ((Γ ∩ I).card : ℤ) - I.card + 1 := by
      simp only [OMA.S_arxiv_2410_18008.cls]
      rw [OMA.P2410.sumcls, hΓ]; push_cast; ring
    unfold OMA.S_arxiv_2410_18008.cremona
    rw [ha]
    refine Prod.ext ?_ ?_
    · simpa [OMA.S_arxiv_2410_18008.cls] using h1
    · funext i; simpa [OMA.S_arxiv_2410_18008.cls] using h2 i
  have hsplit := Finset.card_sdiff_add_card_inter I Γ
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · have hi : Γ ∩ I = I := Finset.inter_eq_right.mpr h
    have hd : Disjoint I Γᶜ := Finset.disjoint_left.mpr (fun x hx hx' => (Finset.mem_compl.mp hx') (h hx))
    have hu : (I ∪ Γᶜ).card = I.card + 2 := by rw [Finset.card_union_of_disjoint hd, hc]
    apply key
    · intro i
      rw [hi]
      by_cases hiΓ : i ∈ Γ <;> by_cases hiI : i ∈ I <;> simp [hiΓ, hiI] <;> try ring
      exact hiΓ (h hiI)
    · rw [hi, hu]; push_cast; ring
  · have hsub : Γᶜ ⊆ I := fun x hx => by
      by_contra hxI; exact (Finset.mem_compl.mp hx) (h (Finset.mem_compl.mpr hxI))
    have he : I \ Γ = Γᶜ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_compl]
      exact ⟨fun hx => hx.2, fun hx => ⟨hsub (Finset.mem_compl.mpr hx), hx⟩⟩
    rw [he, hc, Finset.inter_comm] at hsplit
    have hJ : (I \ Γᶜ).card = I.card - 2 := by rw [Finset.card_sdiff_of_subset hsub, hc]
    have hz : ((Γ ∩ I).card : ℤ) - I.card + 1 = -1 := by omega
    apply key
    · intro i
      rw [hz]
      by_cases hiΓ : i ∈ Γ <;> by_cases hiI : i ∈ I <;> simp [hiΓ, hiI]
      exact hiI (hsub (Finset.mem_compl.mpr hiΓ))
    · rw [hz, hJ]
      push_cast [show 2 ≤ I.card by omega]; ring
  · obtain ⟨x, hxI, hxΓ⟩ := Finset.not_subset.mp h1
    obtain ⟨y, hyI, hyΓ⟩ := Finset.not_subset.mp h2
    have h3 := Finset.card_sdiff_add_card_inter Γᶜ I
    rw [hc] at h3
    have p1 : 1 ≤ (Γᶜ ∩ I).card := Finset.card_pos.mpr ⟨x, by simp [hxI, hxΓ]⟩
    have p2 : 1 ≤ (Γᶜ \ I).card := Finset.card_pos.mpr ⟨y, by simp_all⟩
    have he : I \ Γ = Γᶜ ∩ I := by ext z; simp [and_comm]
    rw [he] at hsplit
    have hz : ((Γ ∩ I).card : ℤ) - I.card + 1 = 0 := by
      rw [Finset.inter_comm Γ I]; omega
    apply key
    · intro i
      rw [hz]
      by_cases hiΓ : i ∈ Γ <;> by_cases hiI : i ∈ I <;> simp [hiΓ, hiI]
    · rw [hz]; ring
