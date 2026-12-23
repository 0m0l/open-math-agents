import OMAStatements.S_mo_272816
import Mathlib

namespace OMA.Q272816
open OMA.S_mo_272816

/-- Cast an integer vector to a real vector. -/
noncomputable def cv (a : Fin 8 → ℤ) : Fin 8 → ℝ := fun i => (a i : ℝ)

/-- Integer rows forming a frame: even sums, norm 4, pairwise orthogonal. -/
def Good (M : Fin 8 → Fin 8 → ℤ) : Prop :=
  (∀ i, (∑ k, M i k) % 2 = 0 ∧ ∑ k, M i k * M i k = 4) ∧
    ∀ i j, i ≠ j → ∑ k, M i k * M j k = 0

instance (M : Fin 8 → Fin 8 → ℤ) : Decidable (Good M) := by unfold Good; infer_instance

lemma ip_cv (a b : Fin 8 → ℤ) : ip (cv a) (cv b) = ((∑ k, a k * b k : ℤ) : ℝ) := by
  simp [ip, cv]

lemma ip_neg_left (x y : Fin 8 → ℝ) : ip (-x) y = - ip x y := by simp [ip]
lemma ip_neg_right (x y : Fin 8 → ℝ) : ip x (-y) = - ip x y := by simp [ip]

lemma cv_mem (a : Fin 8 → ℤ) (h : (∑ k, a k) % 2 = 0) : cv a ∈ E8 := by
  refine ⟨Or.inl fun i => ⟨a i, rfl⟩, (∑ k, a k) / 2, ?_⟩
  have h2 : (∑ k, a k) = 2 * ((∑ k, a k) / 2) := by omega
  have h3 : (∑ i, cv a i) = ((∑ k, a k : ℤ) : ℝ) := by simp [cv]
  rw [h3]
  exact_mod_cast h2

lemma isFrame_of_good (M : Fin 8 → Fin 8 → ℤ) (hM : Good M) :
    IsFrame {w | ∃ i, w = cv (M i) ∨ w = -cv (M i)} := by
  refine ⟨fun i => cv (M i), fun i => ⟨cv_mem _ (hM.1 i).1, ?_⟩, fun i j hij => ?_, rfl⟩
  · rw [nrm, ip_cv, (hM.1 i).2]; norm_num
  · rw [ip_cv, hM.2 i j hij]; norm_num

/-- Indicator that `±a` meets `S`. -/
noncomputable def ind (S : Set (Fin 8 → ℝ)) (a : Fin 8 → ℤ) : ℤ :=
  open Classical in if cv a ∈ S ∨ -cv a ∈ S then 1 else 0

lemma sum_ind (S : Set (Fin 8 → ℝ)) (hS : IsNiceChoice S) (M : Fin 8 → Fin 8 → ℤ)
    (hM : Good M) : ∑ i, ind S (M i) = 1 := by
  obtain ⟨w, ⟨⟨i, hwi⟩, hwS⟩, huniq⟩ := hS.2.2.2.2.2 _ (isFrame_of_good M hM)
  have hn : ∀ i, ip (cv (M i)) (cv (M i)) = 4 := fun i => by
    rw [ip_cv, (hM.1 i).2]; norm_num
  have ho : ∀ i j, i ≠ j → ip (cv (M i)) (cv (M j)) = 0 := fun i j hij => by
    rw [ip_cv, hM.2 i j hij]; norm_num
  have hi : ind S (M i) = 1 := by
    unfold ind
    rw [if_pos]
    rcases hwi with rfl | rfl
    · exact Or.inl hwS
    · exact Or.inr hwS
  have hj : ∀ j, j ≠ i → ind S (M j) = 0 := by
    intro j hji
    unfold ind
    rw [if_neg]
    rintro (hj | hj)
    · have := huniq _ ⟨⟨j, Or.inl rfl⟩, hj⟩
      have h0 := ho j i hji
      rcases hwi with rfl | rfl
      · rw [this] at h0; rw [hn i] at h0; norm_num at h0
      · rw [this, ip_neg_left] at h0; rw [hn i] at h0; norm_num at h0
    · have := huniq _ ⟨⟨j, Or.inr rfl⟩, hj⟩
      have h0 := ho j i hji
      have h1 : ip (-cv (M j)) (cv (M i)) = 0 := by rw [ip_neg_left, h0]; norm_num
      rcases hwi with rfl | rfl
      · rw [this] at h1; rw [hn i] at h1; norm_num at h1
      · rw [this, ip_neg_left] at h1; rw [hn i] at h1; norm_num at h1
  rw [Finset.sum_eq_single i (fun j _ hji => hj j hji) (fun h => absurd (Finset.mem_univ i) h), hi]

def M0 : Fin 8 → Fin 8 → ℤ :=
  ![![0,0,0,0,1,-1,1,1],
    ![0,0,1,1,0,0,-1,1],
    ![0,1,0,-1,0,1,0,1],
    ![0,1,1,0,1,0,0,-1],
    ![1,0,0,-1,0,-1,-1,0],
    ![1,0,1,0,-1,0,1,0],
    ![1,1,-1,1,0,0,0,0],
    ![1,-1,0,0,1,1,0,0]]

lemma good0 : Good M0 := by decide

def M1 : Fin 8 → Fin 8 → ℤ :=
  ![![0,0,0,0,0,0,0,2],
    ![0,0,0,2,0,0,0,0],
    ![0,1,1,0,0,-1,1,0],
    ![0,1,-1,0,0,-1,-1,0],
    ![1,0,1,0,1,0,-1,0],
    ![1,0,-1,0,1,0,1,0],
    ![1,1,0,0,-1,1,0,0],
    ![1,-1,0,0,-1,-1,0,0]]

lemma good1 : Good M1 := by decide

def M2 : Fin 8 → Fin 8 → ℤ :=
  ![![0,0,0,0,1,-1,1,-1],
    ![0,0,1,1,-1,-1,0,0],
    ![0,0,1,-1,0,0,1,1],
    ![0,2,0,0,0,0,0,0],
    ![1,0,0,1,1,0,0,1],
    ![1,0,0,-1,0,-1,-1,0],
    ![1,0,1,0,0,1,0,-1],
    ![1,0,-1,0,-1,0,1,0]]

lemma good2 : Good M2 := by decide

def M3 : Fin 8 → Fin 8 → ℤ :=
  ![![0,0,0,0,1,1,1,1],
    ![0,0,1,1,1,-1,0,0],
    ![0,1,0,1,-1,0,1,0],
    ![0,1,-1,0,1,0,0,-1],
    ![1,0,0,-1,0,-1,1,0],
    ![1,0,1,0,0,1,0,-1],
    ![1,1,0,0,0,0,-1,1],
    ![1,-1,-1,1,0,0,0,0]]

lemma good3 : Good M3 := by decide

def M4 : Fin 8 → Fin 8 → ℤ :=
  ![![0,0,0,0,1,-1,1,-1],
    ![0,0,0,2,0,0,0,0],
    ![0,1,1,0,0,-1,-1,0],
    ![0,1,-1,0,-1,0,0,-1],
    ![1,0,1,0,-1,0,1,0],
    ![1,0,-1,0,0,-1,0,1],
    ![1,1,0,0,1,1,0,0],
    ![1,-1,0,0,0,0,-1,-1]]

lemma good4 : Good M4 := by decide

def M5 : Fin 8 → Fin 8 → ℤ :=
  ![![0,0,1,1,0,0,-1,1],
    ![0,0,1,-1,0,0,1,1],
    ![0,1,0,1,1,0,1,0],
    ![0,1,0,-1,1,0,-1,0],
    ![1,0,1,0,0,-1,0,-1],
    ![1,0,-1,0,0,-1,0,1],
    ![1,1,0,0,-1,1,0,0],
    ![1,-1,0,0,1,1,0,0]]

lemma good5 : Good M5 := by decide

def M6 : Fin 8 → Fin 8 → ℤ :=
  ![![0,0,0,0,1,-1,1,1],
    ![0,0,0,2,0,0,0,0],
    ![0,1,1,0,-1,0,0,1],
    ![0,1,-1,0,0,-1,-1,0],
    ![1,0,1,0,0,-1,0,-1],
    ![1,0,-1,0,-1,0,1,0],
    ![1,1,0,0,1,1,0,0],
    ![1,-1,0,0,0,0,-1,1]]

lemma good6 : Good M6 := by decide

def M7 : Fin 8 → Fin 8 → ℤ :=
  ![![0,0,1,1,-1,-1,0,0],
    ![0,0,1,-1,-1,1,0,0],
    ![0,1,1,0,1,0,0,-1],
    ![0,1,-1,0,-1,0,0,-1],
    ![1,0,0,1,0,1,1,0],
    ![1,0,0,-1,0,-1,1,0],
    ![1,1,0,0,0,0,-1,1],
    ![1,-1,0,0,0,0,-1,-1]]

lemma good7 : Good M7 := by decide

def M8 : Fin 8 → Fin 8 → ℤ :=
  ![![0,1,0,1,-1,0,1,0],
    ![0,1,0,-1,0,1,0,1],
    ![0,1,1,0,0,-1,-1,0],
    ![0,1,-1,0,1,0,0,-1],
    ![1,0,0,1,1,0,0,1],
    ![1,0,0,-1,0,-1,1,0],
    ![1,0,1,0,0,1,0,-1],
    ![1,0,-1,0,-1,0,-1,0]]

lemma good8 : Good M8 := by decide

def M9 : Fin 8 → Fin 8 → ℤ :=
  ![![0,0,0,0,1,1,-1,1],
    ![0,0,0,0,1,-1,-1,-1],
    ![0,0,0,2,0,0,0,0],
    ![0,2,0,0,0,0,0,0],
    ![1,0,1,0,0,1,0,-1],
    ![1,0,1,0,0,-1,0,1],
    ![1,0,-1,0,1,0,1,0],
    ![1,0,-1,0,-1,0,-1,0]]

lemma good9 : Good M9 := by decide

def M10 : Fin 8 → Fin 8 → ℤ :=
  ![![0,0,0,0,0,0,0,2],
    ![0,0,1,-1,-1,1,0,0],
    ![0,1,0,1,-1,0,-1,0],
    ![0,1,1,0,0,-1,1,0],
    ![1,0,0,1,0,1,1,0],
    ![1,0,1,0,1,0,-1,0],
    ![1,1,-1,-1,0,0,0,0],
    ![1,-1,0,0,-1,-1,0,0]]

lemma good10 : Good M10 := by decide

def M11 : Fin 8 → Fin 8 → ℤ :=
  ![![0,0,0,0,1,1,1,1],
    ![0,0,1,1,1,-1,0,0],
    ![0,1,0,-1,1,0,-1,0],
    ![0,1,1,0,-1,0,0,1],
    ![1,0,0,-1,0,-1,1,0],
    ![1,0,1,0,0,1,0,-1],
    ![1,1,-1,1,0,0,0,0],
    ![1,-1,0,0,0,0,-1,1]]

lemma good11 : Good M11 := by decide

def M12 : Fin 8 → Fin 8 → ℤ :=
  ![![0,0,0,0,1,1,-1,1],
    ![0,0,0,0,1,-1,-1,-1],
    ![0,1,0,1,1,0,1,0],
    ![0,1,0,1,-1,0,-1,0],
    ![1,0,1,0,0,1,0,-1],
    ![1,0,1,0,0,-1,0,1],
    ![1,1,-1,-1,0,0,0,0],
    ![1,-1,-1,1,0,0,0,0]]

lemma good12 : Good M12 := by decide

/-- No nice choice exists: the frames `M0, …` are 13 genuine "frames" in the sense of
`IsFrame`, and every vector occurs in an even number of them, so the indicator sums
cannot all be `1`. -/
lemma no_nice (S : Set (Fin 8 → ℝ)) (hS : IsNiceChoice S) : False := by
  have h0 := sum_ind S hS M0 good0
  have h1 := sum_ind S hS M1 good1
  have h2 := sum_ind S hS M2 good2
  have h3 := sum_ind S hS M3 good3
  have h4 := sum_ind S hS M4 good4
  have h5 := sum_ind S hS M5 good5
  have h6 := sum_ind S hS M6 good6
  have h7 := sum_ind S hS M7 good7
  have h8 := sum_ind S hS M8 good8
  have h9 := sum_ind S hS M9 good9
  have h10 := sum_ind S hS M10 good10
  have h11 := sum_ind S hS M11 good11
  have h12 := sum_ind S hS M12 good12
  simp only [Fin.sum_univ_eight, M0, M1, M2, M3, M4, M5, M6, M7, M8, M9, M10, M11, M12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  omega

end OMA.Q272816

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272816.main) := by
  rintro ⟨⟨S, hS⟩, -⟩
  exact OMA.Q272816.no_nice S hS
