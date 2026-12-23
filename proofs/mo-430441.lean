import OMAStatements.S_mo_430441

open OMA.S_mo_430441
open scoped BigOperators
namespace OMA.P_mo_430441

lemma fg_div_trivial (G : Type) [AddCommGroup G] [AddGroup.FG G]
    (h : ∀ n : ℕ, 0 < n → ∀ x : G, ∃ y : G, n • y = x) (x : G) : x = 0 := by
  classical
  obtain ⟨n, ι, hi, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have hdiv : ∀ k : ℕ, 0 < k → ∀ z : (Fin n →₀ ℤ) × (DirectSum ι (fun i => ZMod (p i ^ e i))),
      ∃ w, k • w = z := by
    intro k hk z
    obtain ⟨y, hy⟩ := h k hk (f.symm z)
    exact ⟨f y, by rw [← map_nsmul, hy, f.apply_symm_apply]⟩
  have hfirst : ∀ i : Fin n, False := by
    intro i
    obtain ⟨y, hy⟩ := hdiv 2 (by decide) (Finsupp.single i 1, 0)
    have hh := congrArg (fun z : (Fin n →₀ ℤ) × (DirectSum ι (fun i => ZMod (p i ^ e i))) => z.1 i) hy
    simp at hh
    omega
  apply f.injective
  rw [map_zero]
  apply Prod.ext
  · ext i
    exact (hfirst i).elim
  · ext i
    have hk : 0 < p i ^ e i := pow_pos (hp i).pos _
    obtain ⟨y, hy⟩ := hdiv (p i ^ e i) hk (f x)
    have hh := congrArg (fun z : (Fin n →₀ ℤ) × (DirectSum ι (fun i => ZMod (p i ^ e i))) => z.2 i) hy
    change ((p i ^ e i) • y.2) i = (f x).2 i at hh
    rw [DFinsupp.nsmul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul] at hh
    simpa using hh.symm

lemma outside_group (S : Set ℝ) (F : Finset ℝ) (hS : AddSubmonoid.closure S = ⊤) :
    AddSubgroup.closure (S \ (F : Set ℝ)) = ⊤ := by
  classical
  let H := AddSubgroup.closure (S \ (F : Set ℝ))
  let q := QuotientAddGroup.mk' H
  have htop : AddSubgroup.closure (q '' (F : Set ℝ)) = ⊤ := by
    apply top_le_iff.mp
    intro x hx
    clear hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H x
    have hy : y ∈ AddSubmonoid.closure S := by simp [hS]
    induction hy using AddSubmonoid.closure_induction with
    | mem t ht =>
      by_cases htF : t ∈ F
      · exact AddSubgroup.subset_closure ⟨t, htF, rfl⟩
      · have hz : q t = 0 := QuotientAddGroup.eq_zero_iff t |>.mpr (AddSubgroup.subset_closure ⟨ht, htF⟩)
        rw [hz]; exact zero_mem _
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  letI : AddGroup.FG (ℝ ⧸ H) := AddGroup.fg_iff.mpr ⟨_, htop, F.finite_toSet.image _⟩
  apply top_le_iff.mp
  intro x _
  apply (QuotientAddGroup.eq_zero_iff x).mp
  apply fg_div_trivial
  intro n hn z
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H z
  refine ⟨q (y / n), ?_⟩
  rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀]
  exact_mod_cast hn.ne'

lemma common_shift (C : AddSubmonoid ℝ) (F : Finset ℝ)
    (h : ∀ x : ℝ, ∃ a ∈ C, ∃ b ∈ C, x = a - b) :
    ∃ b ∈ C, ∀ x ∈ F, x + b ∈ C := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | @insert x F hx ih =>
    obtain ⟨b, hb, hF⟩ := ih
    obtain ⟨a, ha, c, hc, he⟩ := h x
    refine ⟨b + c, add_mem hb hc, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [show y + (b + c) = a + b by linarith]
      exact add_mem ha hb
    · rw [← add_assoc]
      exact add_mem (hF y hy) hc

lemma rep {S : Set ℝ} {x : ℝ} (h : x ∈ AddSubmonoid.closure S) :
    ∃ f : ℝ →₀ ℕ, (↑f.support : Set ℝ) ⊆ S ∧ (Finsupp.linearCombination ℕ (id : ℝ → ℝ)) f = x := by
  classical
  induction h using AddSubmonoid.closure_induction with
  | mem x hx => exact ⟨Finsupp.single x 1, by simpa, by simp [Finsupp.linearCombination_single]⟩
  | zero => exact ⟨0, by simp, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨g, hg, rfl⟩ := hy
    refine ⟨f + g, ?_, map_add _ _ _⟩
    intro t ht
    rcases Finset.mem_union.mp (Finsupp.support_add ht) with ht | ht
    · exact hf ht
    · exact hg ht

lemma val_mem {S : Set ℝ} (f : ℝ →₀ ℕ) (hf : (↑f.support : Set ℝ) ⊆ S) :
    (Finsupp.linearCombination ℕ (id : ℝ → ℝ)) f ∈ AddSubmonoid.closure S := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact AddSubmonoid.sum_mem _ fun x hx => nsmul_mem (AddSubmonoid.subset_closure (hf hx)) _

lemma monoid_to_semigroup {S : Set ℝ} (h : AddSubmonoid.closure S = ⊤) :
    AddSubsemigroup.closure S = ⊤ := by
  have H : ∀ x : ℝ, x ≠ 0 → x ∈ AddSubsemigroup.closure S := by
    intro x hx
    have hm : x ∈ AddSubmonoid.closure S := by simp [h]
    have hu : x = 0 ∨ x ∈ AddSubsemigroup.closure S := by
      clear hx
      induction hm using AddSubmonoid.closure_induction with
      | mem t ht => exact Or.inr (AddSubsemigroup.subset_closure ht)
      | zero => exact Or.inl rfl
      | add a b _ _ ha hb =>
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · simp
        · simpa using Or.inr hb
        · simpa using Or.inr ha
        · exact Or.inr (add_mem ha hb)
    exact hu.resolve_left hx
  apply top_le_iff.mp
  intro x _
  by_cases hx : x = 0
  · rw [hx, ← add_neg_cancel (1 : ℝ)]
    exact add_mem (H 1 one_ne_zero) (H (-1) (by norm_num))
  · exact H x hx

end OMA.P_mo_430441

open OMA.P_mo_430441

theorem OMA.solution : type_of% @OMA.S_mo_430441.main := by
  classical
  rintro ⟨S, hS, hmin⟩
  have hm : AddSubmonoid.closure S = ⊤ := by
    apply top_le_iff.mp
    intro x hx
    clear hx
    have hxs : x ∈ AddSubsemigroup.closure S := by simp [hS]
    induction hxs using AddSubsemigroup.closure_induction with
    | mem t ht => exact AddSubmonoid.subset_closure ht
    | add a b _ _ ha hb => exact add_mem ha hb
  have hessential : ∀ s ∈ S, ∀ n : ℕ, 0 < n →
      n • s ∉ AddSubmonoid.closure (S \ {s}) := by
    intro s hs n hn hns
    let C := AddSubmonoid.closure (S \ {s})
    have hall : ∀ x : ℝ, n • x ∈ C := by
      intro x
      have hx : x ∈ AddSubmonoid.closure S := by simp [hm]
      induction hx using AddSubmonoid.closure_induction with
      | mem t ht =>
        by_cases he : t = s
        · simpa [he] using hns
        · have hh : t ∈ C := AddSubmonoid.subset_closure ⟨ht, he⟩
          exact nsmul_mem hh _
      | zero => simp
      | add a b _ _ ha hb => rw [nsmul_add]; exact add_mem ha hb
    have hsc : s ∈ C := by
      convert hall (s / n) using 1
      rw [nsmul_eq_mul, mul_div_cancel₀]
      exact_mod_cast hn.ne'
    have hc : C = ⊤ := by
      apply top_le_iff.mp
      rw [← hm]
      apply AddSubmonoid.closure_le.mpr
      intro t ht
      by_cases he : t = s
      · simpa [he] using hsc
      · exact AddSubmonoid.subset_closure ⟨ht, he⟩
    apply hmin (S \ {s}) _ (monoid_to_semigroup hc)
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.diff_subset, ?_⟩
    intro he
    have hh : s ∈ S \ {s} := by rw [he]; exact hs
    exact hh.2 rfl
  obtain ⟨v, hv, hvval⟩ := rep (show (1 : ℝ) ∈ AddSubmonoid.closure S by simp [hm])
  have hvne : v.support.Nonempty := by
    by_contra hh
    have hv0 : v = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hh)
    simp [hv0] at hvval
  obtain ⟨s, hs⟩ := hvne
  obtain ⟨w, hw, hwval⟩ := rep (show -s ∈ AddSubmonoid.closure S by simp [hm])
  let r := Finsupp.single s 1 + w
  have hrval : (Finsupp.linearCombination ℕ (id : ℝ → ℝ)) r = 0 := by
    rw [show r = Finsupp.single s 1 + w from rfl, map_add, hwval]
    simp [Finsupp.linearCombination_single]
  have hrs : s ∈ r.support := by simp [r, Finsupp.mem_support_iff, Finsupp.add_apply]
  have hrS : (↑r.support : Set ℝ) ⊆ S := by
    intro t ht
    rcases Finset.mem_union.mp (Finsupp.support_add ht) with ht | ht
    · have : t = s := by simpa using ht
      simpa [this] using hv hs
    · exact hw ht
  let C := AddSubmonoid.closure (S \ (r.support : Set ℝ))
  have hgroup := outside_group S r.support hm
  have hdiff : ∀ x : ℝ, ∃ a ∈ C, ∃ b ∈ C, x = a - b := by
    intro x
    have hx : x ∈ AddSubgroup.closure (S \ (r.support : Set ℝ)) := by simp [hgroup]
    induction hx using AddSubgroup.closure_induction with
    | mem t ht => exact ⟨t, AddSubmonoid.subset_closure ht, 0, zero_mem _, by simp⟩
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, hu, v, hv, he⟩ := ha
      obtain ⟨w, hw, z, hz, he'⟩ := hb
      exact ⟨u+w, add_mem hu hw, v+z, add_mem hv hz, by linarith⟩
    | neg a _ ha =>
      obtain ⟨u, hu, v, hv, he⟩ := ha
      exact ⟨v, hv, u, hu, by linarith⟩
  obtain ⟨b, hb, hbF⟩ := common_shift C r.support hdiff
  obtain ⟨g, hg, hgv⟩ := rep (show -b ∈ AddSubmonoid.closure S by simp [hm])
  obtain ⟨t, ht, hminratio⟩ := Finset.exists_min_image r.support
    (fun x => (g x : ℝ) / (r x : ℝ)) ⟨s, hrs⟩
  have hrpos : ∀ x ∈ r.support, 0 < r x := fun x hx => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  have hle : g t • r ≤ r t • g := by
    intro x
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ r.support
    · rw [mul_comm (r t) (g x)]
      exact_mod_cast (div_le_div_iff₀ (by exact_mod_cast hrpos t ht) (by exact_mod_cast hrpos x hx)).mp (hminratio x hx)
    · have hz : r x = 0 := by simpa [Finsupp.mem_support_iff] using hx
      simp [hz]
  let d := r t • g - g t • r
  have hdval : (Finsupp.linearCombination ℕ (id : ℝ → ℝ)) d = -(r t • b) := by
    have he : d + g t • r = r t • g := tsub_add_cancel_of_le hle
    have he' := congrArg (Finsupp.linearCombination ℕ (id : ℝ → ℝ)) he
    simp [hrval, hgv] at he'
    simpa [nsmul_eq_mul] using he'
  have hd0 : d t = 0 := by simp [d, Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have hdS : (↑d.support : Set ℝ) ⊆ S \ {t} := by
    intro x hx
    have hdx := Finsupp.mem_support_iff.mp hx
    refine ⟨hg (Finsupp.mem_support_iff.mpr ?_), ?_⟩
    · intro he
      simp [d, Finsupp.tsub_apply, Finsupp.smul_apply, he] at hdx
    · intro he
      have : x = t := he
      exact hdx (this ▸ hd0)
  have h1 : t + b ∈ AddSubmonoid.closure (S \ {t}) :=
    AddSubmonoid.closure_mono (by intro x hx; exact ⟨hx.1, fun he => hx.2 (show x ∈ r.support from (show x = t from he) ▸ ht)⟩) (hbF t ht)
  have h2 := add_mem (nsmul_mem h1 (r t)) (val_mem d hdS)
  rw [hdval, nsmul_add, add_neg_cancel_right] at h2
  exact hessential t (hrS ht) (r t) (hrpos t ht) h2
