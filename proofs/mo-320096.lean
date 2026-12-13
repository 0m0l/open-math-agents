import OMAStatements.S_mo_320096

open Set Pointwise

namespace OMA.Aux320096

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def Good (x : G) (U B C : Set G) (PQ : Set G × Set G) : Prop :=
  IsOpen PQ.1 ∧ IsOpen PQ.2 ∧ PQ.1 ⊆ B ∧ PQ.2 ⊆ C ∧ PQ.1.Nonempty ∧ PQ.1 * PQ.2 ⊆ U ∧
    ∀ p ∈ PQ.1, p⁻¹ * x ∈ PQ.2

open Classical in
noncomputable def pick (x : G) (U B C : Set G) : Set G × Set G :=
  if h : ∃ PQ, Good x U B C PQ then h.choose else (univ, univ)

lemma good_exists (x : G) (U B C : Set G) (hU : IsOpen U) (hx : x ∈ U) (hB : IsOpen B)
    (hC : IsOpen C) (hxBC : x ∈ B * C) : ∃ PQ, Good x U B C PQ := by
  obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_mul.1 hxBC
  have hpre : IsOpen ((fun p : G × G => p.1 * p.2) ⁻¹' U) := hU.preimage (by fun_prop)
  obtain ⟨u, v, hu, hv, hbu, hcv, huv⟩ := isOpen_prod_iff.1 hpre b c hx
  refine ⟨(u ∩ B ∩ {p | p⁻¹ * (b * c) ∈ v ∩ C}, v ∩ C), ?_, hv.inter hC, ?_, inter_subset_right,
    ⟨b, ⟨⟨hbu, hb⟩, ?_⟩⟩, ?_, ?_⟩
  · exact (hu.inter hB).inter ((hv.inter hC).preimage (by fun_prop))
  · intro p hp; exact hp.1.2
  · show b⁻¹ * (b * c) ∈ v ∩ C
    rw [inv_mul_cancel_left]; exact ⟨hcv, hc⟩
  · rintro _ ⟨p, hp, q, hq, rfl⟩
    exact huv (Set.mk_mem_prod hp.1.1 hq.1)
  · intro p hp; exact hp.2

lemma pick_good (x : G) (U B C : Set G) (h : ∃ PQ, Good x U B C PQ) :
    Good x U B C (pick x U B C) := by
  unfold pick; rw [dif_pos h]; exact h.choose_spec


def cur (σ : List (Set G) → Set G) (l : List (Set G)) : Set G := if l = [] then univ else σ l

noncomputable def step (σ : List (Set G) → Set G) (s : List (Set G) × List (Set G))
    (xu : G × Set G) : List (Set G) × List (Set G) :=
  ((s.1 ++ [(pick xu.1 xu.2 (cur σ s.1) (cur σ s.2)).1]),
   (s.2 ++ [(pick xu.1 xu.2 (cur σ s.1) (cur σ s.2)).2 ∩
      {c | xu.1 * c⁻¹ ∈ σ (s.1 ++ [(pick xu.1 xu.2 (cur σ s.1) (cur σ s.2)).1])}]))

noncomputable def st (σ : List (Set G) → Set G) (l : List (G × Set G)) :
    List (Set G) × List (Set G) := l.foldl (step σ) ([], [])

noncomputable def sPrev (σ : List (Set G) → Set G) (P : ℕ → G × Set G) :
    ℕ → List (Set G) × List (Set G)
  | 0 => ([], [])
  | n + 1 => st σ (List.ofFn fun i : Fin (n + 1) => P i)

noncomputable def PQ (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (n : ℕ) : Set G × Set G :=
  pick (P n).1 (P n).2 (cur σ (sPrev σ P n).1) (cur σ (sPrev σ P n).2)

noncomputable def A1 (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (n : ℕ) : Set G :=
  (PQ σ P n).1

noncomputable def A2 (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (n : ℕ) : Set G :=
  (PQ σ P n).2 ∩ {c | (P n).1 * c⁻¹ ∈ σ ((sPrev σ P n).1 ++ [A1 σ P n])}

lemma ofFn_succ_app {α : Type} (a : ℕ → α) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 2) => a i) = (List.ofFn fun i : Fin (n + 1) => a i) ++ [a (n + 1)] := by
  rw [List.ofFn_succ', List.concat_eq_append]; simp

lemma st_eq (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (n : ℕ) :
    st σ (List.ofFn fun i : Fin (n + 1) => P i) =
      ((sPrev σ P n).1 ++ [A1 σ P n], (sPrev σ P n).2 ++ [A2 σ P n]) := by
  cases n with
  | zero => simp [st, sPrev, step, A1, A2, PQ]
  | succ m =>
    rw [ofFn_succ_app, st, List.foldl_concat]
    rfl

lemma lists (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (n : ℕ) :
    (st σ (List.ofFn fun i : Fin (n + 1) => P i)).1 = (List.ofFn fun i : Fin (n + 1) => A1 σ P i) ∧
    (st σ (List.ofFn fun i : Fin (n + 1) => P i)).2 = (List.ofFn fun i : Fin (n + 1) => A2 σ P i) := by
  induction n with
  | zero => rw [st_eq]; simp [sPrev]
  | succ m ih =>
    rw [st_eq, ofFn_succ_app, ofFn_succ_app]
    simp only [sPrev]
    rw [ih.1, ih.2]; simp


def LegA (σ : List (Set G) → Set G) (A : ℕ → Set G) (k : ℕ) : Prop :=
  IsOpen (A k) ∧ (A k).Nonempty ∧ ∀ j, k = j + 1 → A k ⊆ σ (List.ofFn fun i : Fin (j + 1) => A i)

def SigmaOK (σ : List (Set G) → Set G) : Prop :=
  ∀ (U : ℕ → Set G) (n : ℕ),
    (∀ k ≤ n, IsOpen (U k) ∧ (U k).Nonempty ∧
      ∀ j, k = j + 1 → U k ⊆ σ (List.ofFn fun i : Fin (j + 1) => U i)) →
    IsOpen (σ (List.ofFn fun i : Fin (n + 1) => U i)) ∧
      (σ (List.ofFn fun i : Fin (n + 1) => U i)).Nonempty ∧
      σ (List.ofFn fun i : Fin (n + 1) => U i) ⊆ U n

lemma app_eq1 (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (n : ℕ) :
    (sPrev σ P n).1 ++ [A1 σ P n] = List.ofFn fun i : Fin (n + 1) => A1 σ P i := by
  have := (lists σ P n).1; rw [st_eq] at this; exact this

lemma cur_succ1 (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (m : ℕ) :
    cur σ (sPrev σ P (m + 1)).1 = σ (List.ofFn fun i : Fin (m + 1) => A1 σ P i) := by
  change cur σ (st σ (List.ofFn fun i : Fin (m + 1) => P i)).1 = _
  rw [(lists σ P m).1, cur, if_neg (by simp)]

lemma cur_succ2 (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (m : ℕ) :
    cur σ (sPrev σ P (m + 1)).2 = σ (List.ofFn fun i : Fin (m + 1) => A2 σ P i) := by
  change cur σ (st σ (List.ofFn fun i : Fin (m + 1) => P i)).2 = _
  rw [(lists σ P m).2, cur, if_neg (by simp)]

lemma core (σ : List (Set G) → Set G) (hσ : SigmaOK σ) (P : ℕ → G × Set G) (n : ℕ)
    (Bp Cp : Set G) (h1 : cur σ (sPrev σ P n).1 = Bp) (h2 : cur σ (sPrev σ P n).2 = Cp)
    (hBo : IsOpen Bp) (hCo : IsOpen Cp) (hx : (P n).1 ∈ Bp * Cp) (hU : IsOpen (P n).2)
    (hxU : (P n).1 ∈ (P n).2)
    (hp1 : ∀ k < n, LegA σ (A1 σ P) k) (hp2 : ∀ k < n, LegA σ (A2 σ P) k)
    (hlink : ∀ j, n = j + 1 → Bp = σ (List.ofFn fun i : Fin (j + 1) => A1 σ P i) ∧
      Cp = σ (List.ofFn fun i : Fin (j + 1) => A2 σ P i)) :
    (∀ k ≤ n, LegA σ (A1 σ P) k) ∧ (∀ k ≤ n, LegA σ (A2 σ P) k) ∧
      IsOpen (σ (List.ofFn fun i : Fin (n + 1) => A1 σ P i) *
        σ (List.ofFn fun i : Fin (n + 1) => A2 σ P i)) ∧
      (P n).1 ∈ σ (List.ofFn fun i : Fin (n + 1) => A1 σ P i) *
        σ (List.ofFn fun i : Fin (n + 1) => A2 σ P i) ∧
      σ (List.ofFn fun i : Fin (n + 1) => A1 σ P i) *
        σ (List.ofFn fun i : Fin (n + 1) => A2 σ P i) ⊆ (P n).2 := by
  have hg : Good (P n).1 (P n).2 Bp Cp (PQ σ P n) := by
    unfold PQ; rw [h1, h2]
    exact pick_good _ _ _ _ (good_exists _ _ _ _ hU hxU hBo hCo hx)
  obtain ⟨hPo, hQo, hPB, hQC, hPne, hPQU, hPx⟩ := hg
  have leg1 : ∀ k ≤ n, LegA σ (A1 σ P) k := by
    intro k hk
    rcases lt_or_eq_of_le hk with hk | rfl
    · exact hp1 k hk
    · refine ⟨hPo, hPne, ?_⟩
      intro j hj
      rw [← (hlink j hj).1]; exact hPB
  obtain ⟨hBo', hBne, hBsub⟩ := hσ (A1 σ P) n leg1
  have hA2o : IsOpen (A2 σ P n) := by
    unfold A2; rw [app_eq1]
    exact hQo.inter (hBo'.preimage (by fun_prop))
  have hA2ne : (A2 σ P n).Nonempty := by
    obtain ⟨b, hb⟩ := hBne
    refine ⟨b⁻¹ * (P n).1, hPx b (hBsub hb), ?_⟩
    show (P n).1 * (b⁻¹ * (P n).1)⁻¹ ∈ σ ((sPrev σ P n).1 ++ [A1 σ P n])
    rw [app_eq1]; simpa using hb
  have leg2 : ∀ k ≤ n, LegA σ (A2 σ P) k := by
    intro k hk
    rcases lt_or_eq_of_le hk with hk | rfl
    · exact hp2 k hk
    · refine ⟨hA2o, hA2ne, ?_⟩
      intro j hj
      rw [← (hlink j hj).2]; exact fun c hc => hQC hc.1
  obtain ⟨hCo', hCne, hCsub⟩ := hσ (A2 σ P) n leg2
  refine ⟨leg1, leg2, hBo'.mul_right, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hCne
    have hc' := hCsub hc
    have hb : (P n).1 * c⁻¹ ∈ σ (List.ofFn fun i : Fin (n + 1) => A1 σ P i) := by
      have : (P n).1 * c⁻¹ ∈ σ ((sPrev σ P n).1 ++ [A1 σ P n]) := hc'.2
      rwa [app_eq1] at this
    exact Set.mem_mul.2 ⟨_, hb, c, hc, by group⟩
  · exact (Set.mul_subset_mul (hBsub.trans subset_rfl) (fun c hc => (hCsub hc).1)).trans hPQU


noncomputable def T (σ : List (Set G) → Set G) (l : List (G × Set G)) : Set G :=
  σ (st σ l).1 * σ (st σ l).2

lemma T_eq (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (n : ℕ) :
    T σ (List.ofFn fun i : Fin (n + 1) => P i) =
      σ (List.ofFn fun i : Fin (n + 1) => A1 σ P i) *
        σ (List.ofFn fun i : Fin (n + 1) => A2 σ P i) := by
  unfold T; rw [(lists σ P n).1, (lists σ P n).2]

lemma main_ind (σ : List (Set G) → Set G) (hσ : SigmaOK σ) (P : ℕ → G × Set G) (n : ℕ)
    (hP : ∀ k ≤ n, IsOpen (P k).2 ∧ (P k).1 ∈ (P k).2 ∧
      ∀ j, k = j + 1 → (P k).2 ⊆ T σ (List.ofFn fun i : Fin (j + 1) => P i)) :
    (∀ k ≤ n, LegA σ (A1 σ P) k) ∧ (∀ k ≤ n, LegA σ (A2 σ P) k) ∧
      IsOpen (T σ (List.ofFn fun i : Fin (n + 1) => P i)) ∧
      (P n).1 ∈ T σ (List.ofFn fun i : Fin (n + 1) => P i) ∧
      T σ (List.ofFn fun i : Fin (n + 1) => P i) ⊆ (P n).2 := by
  rw [T_eq]
  induction n with
  | zero =>
    obtain ⟨hU, hx, -⟩ := hP 0 le_rfl
    refine core σ hσ P 0 univ univ (by simp [cur, sPrev]) (by simp [cur, sPrev]) isOpen_univ
      isOpen_univ (Set.mem_mul.2 ⟨(P 0).1, trivial, 1, trivial, mul_one _⟩) hU hx
      (fun k hk => absurd hk (Nat.not_lt_zero _)) (fun k hk => absurd hk (Nat.not_lt_zero _))
      (fun j hj => absurd hj (by omega))
  | succ m ih =>
    have ih' := ih (fun k hk => hP k (by omega))
    obtain ⟨hU, hx, hsub⟩ := hP (m + 1) le_rfl
    have hx' := hsub m rfl hx
    rw [T_eq] at hx'
    refine core σ hσ P (m + 1) _ _ (cur_succ1 σ P m) (cur_succ2 σ P m) (hσ (A1 σ P) m ih'.1).1
      ?_ hx' hU hx (fun k hk => ih'.1 k (by omega)) (fun k hk => ih'.2.1 k (by omega)) ?_
    · obtain ⟨h, -, -⟩ := hσ (A2 σ P) m ih'.2.1; exact h
    · intro j hj
      obtain rfl : j = m := by omega
      exact ⟨rfl, rfl⟩

end OMA.Aux320096

theorem OMA.solution : type_of% @OMA.S_mo_320096.main := by
  intro G _ _ _ ⟨σ, hσa, hσb⟩
  refine ⟨OMA.Aux320096.T σ, ?_, ?_⟩
  · intro P n hP
    exact (OMA.Aux320096.main_ind σ hσa P n hP).2.2
  · intro P hP
    have h := fun n => OMA.Aux320096.main_ind σ hσa P n (fun k _ => hP k)
    obtain ⟨b, hb⟩ := hσb (OMA.Aux320096.A1 σ P) (fun k => (h k).1 k le_rfl)
    obtain ⟨c, hc⟩ := hσb (OMA.Aux320096.A2 σ P) (fun k => (h k).2.1 k le_rfl)
    refine ⟨b * c, Set.mem_iInter.2 fun n => ?_⟩
    rw [OMA.Aux320096.T_eq]
    exact Set.mul_mem_mul (Set.mem_iInter.1 hb n) (Set.mem_iInter.1 hc n)
