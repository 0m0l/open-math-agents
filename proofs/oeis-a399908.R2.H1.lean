import OMAReductions.R_oeis_a399908_R2

namespace OMA.H1Aux
open OMA.S_oeis_a399908 OMA.R_oeis_a399908_R2

def LexR : ℕ × ℕ → ℕ × ℕ → Prop := Prod.Lex (· < ·) (· < ·)

theorem lexR_wf : WellFounded LexR := by
  first
  | exact WellFounded.prod_lex wellFounded_lt wellFounded_lt
  | exact (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  | exact (Prod.lex ⟨_, wellFounded_lt⟩ ⟨_, wellFounded_lt⟩).wf

theorem lex_left {s r j k : ℕ} (h : s < r) : LexR (s,j) (r,k) := by
  unfold LexR; exact Prod.Lex.left _ _ h

theorem lex_right {r j k : ℕ} (h : j < k) : LexR (r,j) (r,k) := by
  unfold LexR; exact Prod.Lex.right _ h

open Classical in
noncomputable def restrict (p : ℕ × ℕ) (IH : ∀ q, LexR q p → ℕ) (s j : ℕ) : ℕ :=
  if hq : LexR (s,j) p then IH (s,j) hq else 0

open Classical in
noncomputable def stepF (p : ℕ × ℕ) (IH : ∀ q, LexR q p → ℕ) : ℕ :=
  if h : ∃ m, allowed (restrict p IH) p.1 p.2 m then Nat.find h else 0

noncomputable def rowsFix (p : ℕ × ℕ) : ℕ := lexR_wf.fix stepF p

noncomputable def rows (r k : ℕ) : ℕ := rowsFix (r,k)

theorem restrict_eq {p : ℕ × ℕ} {s j : ℕ} (h : LexR (s,j) p) :
    restrict p (fun q _ => rowsFix q) s j = rows s j := by
  unfold restrict
  exact dif_pos h

theorem allowed_congr {R S : ℕ → ℕ → ℕ} {r k : ℕ} (h1 : ∀ j < k, R r j = S r j)
    (h2 : ∀ s < r, ∀ j, R s j = S s j) (m : ℕ) : allowed R r k m ↔ allowed S r k m := by
  have e1 : partialSum R r k = partialSum S r k :=
    Finset.sum_congr rfl (fun j hj => h1 j (Finset.mem_range.mp hj))
  have e2 : ∀ s < r, ∀ j, partialSum R s j = partialSum S s j :=
    fun s hs j => Finset.sum_congr rfl (fun i _ => h2 s hs i)
  unfold allowed
  constructor
  · rintro ⟨p, u, v⟩
    refine ⟨p, fun j hj => ?_, fun s hs j hj => ?_⟩
    · rw [← h1 j hj]; exact u j hj
    · rw [← e1, ← e2 s hs j]; exact v s hs j hj
  · rintro ⟨p, u, v⟩
    refine ⟨p, fun j hj => ?_, fun s hs j hj => ?_⟩
    · rw [h1 j hj]; exact u j hj
    · rw [e1, e2 s hs j]; exact v s hs j hj

theorem rows_spec (r k : ℕ) (h : ∃ m, allowed rows r k m) :
    IsLeast {m | allowed rows r k m} (rows r k) := by
  classical
  have key : ∀ m, allowed (restrict (r,k) (fun q _ => rowsFix q)) r k m ↔ allowed rows r k m :=
    fun m => allowed_congr (fun j hj => restrict_eq (lex_right hj))
      (fun s hs j => restrict_eq (lex_left hs)) m
  have h' : ∃ m, allowed (restrict (r,k) (fun q _ => rowsFix q)) r k m := by
    obtain ⟨m, hm⟩ := h
    exact ⟨m, (key m).mpr hm⟩
  have e : rows r k = Nat.find h' := by
    show lexR_wf.fix stepF (r,k) = Nat.find h'
    rw [WellFounded.fix_eq]
    first
    | exact dif_pos h'
    | (unfold stepF; exact dif_pos h')
    | (unfold stepF; rw [dif_pos h'])
    | (simp only [stepF, dif_pos h'])
  rw [e]
  exact ⟨(key _).mp (Nat.find_spec h'), fun m hm => Nat.find_min' h' ((key m).mpr hm)⟩

theorem tri2 (j : ℕ) : 2 * (j+1).choose 2 = j * (j+1) := by
  induction j with
  | zero => decide
  | succ n ih =>
    have h := triangle_step n
    rw [show n+1+1 = n+2 by omega, h]
    nlinarith [ih]

theorem finset_sum_lb (S : Finset ℕ) (hp : ∀ x ∈ S, 0 < x) :
    S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, x := by
  revert hp
  induction S using Finset.induction_on_max
  · intro _; simp
  · rename_i a S hlt ih
    intro hp
    have ha : a ∉ S := fun h => lt_irrefl a (hlt a h)
    have apos : 0 < a := hp a (Finset.mem_insert_self a S)
    have ih' := ih (fun x hx => hp x (Finset.mem_insert_of_mem hx))
    have hsub : S ⊆ Finset.Ico 1 a := by
      intro x hx
      exact Finset.mem_Ico.mpr ⟨hp x (Finset.mem_insert_of_mem hx), hlt x hx⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hc
    have hc' : S.card + 1 ≤ a := by omega
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    nlinarith [ih', hc']

theorem lower_of {a : ℕ → ℕ → ℕ} {s : ℕ} (h : ∀ k, allowed a s k (a s k)) (j : ℕ) :
    (j+1).choose 2 ≤ partialSum a s j := by
  have inj : Set.InjOn (a s) (Finset.range j : Set ℕ) := by
    intro x _ y _ e
    rcases lt_trichotomy x y with hxy|hxy|hxy
    · exact absurd e ((h y).2.1 x hxy)
    · exact hxy
    · exact absurd e.symm ((h x).2.1 y hxy)
  have hsum : partialSum a s j = ∑ x ∈ (Finset.range j).image (a s), x := by
    unfold partialSum
    rw [Finset.sum_image inj]
  have hcard : ((Finset.range j).image (a s)).card = j := by
    rw [Finset.card_image_of_injOn inj, Finset.card_range]
  have lb := finset_sum_lb ((Finset.range j).image (a s)) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (h i).1)
  rw [hcard] at lb
  have t := tri2 j
  first | omega | linarith | nlinarith

theorem exists_allowed (a : ℕ → ℕ → ℕ) (r k : ℕ)
    (lo : ∀ s < r, ∀ j, (j+1).choose 2 ≤ partialSum a s j) :
    ∃ m, allowed a r k m := by
  obtain ⟨P, hP⟩ : ∃ P, P = partialSum a r k := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = P + r + k + 1 := ⟨_, rfl⟩
  obtain ⟨bad, hbad⟩ : ∃ bad : Finset ℕ, bad = (Finset.range k).image (a r) ∪
      ((Finset.range r) ×ˢ (Finset.range (5*c))).image (fun p => partialSum a p.1 p.2 - P) :=
    ⟨_, rfl⟩
  have h1 : bad.card ≤ ((Finset.range k).image (a r)).card +
      (((Finset.range r) ×ˢ (Finset.range (5*c))).image
        (fun p => partialSum a p.1 p.2 - P)).card := by
    rw [hbad]; exact Finset.card_union_le _ _
  have h2 : ((Finset.range k).image (a r)).card ≤ k := by
    have := Finset.card_image_le (s := Finset.range k) (f := a r)
    rwa [Finset.card_range] at this
  have h3 : (((Finset.range r) ×ˢ (Finset.range (5*c))).image
        (fun p => partialSum a p.1 p.2 - P)).card ≤ r * (5*c) := by
    have := Finset.card_image_le (s := (Finset.range r) ×ˢ (Finset.range (5*c)))
      (f := fun p => partialSum a p.1 p.2 - P)
    rwa [Finset.card_product, Finset.card_range, Finset.card_range] at this
  have h4 : r * (5*c) ≤ c * (5*c) := Nat.mul_le_mul (by omega) le_rfl
  have h7 : c ≤ c * c := Nat.le_mul_self c
  have h5 : 1 ≤ c := by omega
  have h6 : k ≤ c := by omega
  have hI : (Finset.Icc 1 (8*c*c)).card = 8*c*c := by
    first | simp | (rw [Nat.card_Icc]; omega)
  have hcard : bad.card < (Finset.Icc 1 (8*c*c)).card := by
    rw [hI]; nlinarith
  have hex : ∃ m ∈ Finset.Icc 1 (8*c*c), m ∉ bad := by
    first
    | exact Finset.exists_mem_notMem_of_card_lt_card hcard
    | exact Finset.exists_mem_not_mem_of_card_lt_card hcard
  obtain ⟨m, hm1, hm2⟩ := hex
  rw [Finset.mem_Icc] at hm1
  obtain ⟨hma, hmb⟩ := hm1
  refine ⟨m, by omega, ?_, ?_⟩
  · intro j hj e
    apply hm2
    rw [hbad]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, e⟩)
  · intro s hs j _ e
    have hl := lo s hs j
    have j5 : j < 5*c := by
      by_contra hcon
      push_neg at hcon
      have t := tri2 j
      have h8 : 5*c*(5*c+1) ≤ j*(j+1) := Nat.mul_le_mul hcon (by omega)
      nlinarith [Nat.zero_le (c*c)]
    apply hm2
    rw [hbad]
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(s,j),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hs, Finset.mem_range.mpr j5⟩, ?_⟩)
    show partialSum a s j - P = m
    omega

theorem rows_greedy : greedy rows := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro k
    apply rows_spec
    apply exists_allowed
    intro s hs j
    exact lower_of (fun k' => (ih s hs k').1) j

end OMA.H1Aux

theorem OMA.solution : OMA.R_oeis_a399908_R2.H1 := by
  show ∃ a : ℕ → ℕ → ℕ, OMA.S_oeis_a399908.greedy a ∧
    ∀ s j, (j+1).choose 2 ≤ OMA.S_oeis_a399908.partialSum a s j
  exact ⟨OMA.H1Aux.rows, OMA.H1Aux.rows_greedy, fun s j =>
    OMA.H1Aux.lower_of (fun k => (OMA.H1Aux.rows_greedy s k).1) j⟩
