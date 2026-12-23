import OMAStatements.S_mo_135393
import Mathlib

namespace OMA.MO135393

def cube : Set (ℕ → ℝ) := Set.pi Set.univ (fun _ : ℕ => Set.Icc (0 : ℝ) 1)

theorem mem_cube (x : ℕ → ℝ) : x ∈ cube ↔ ∀ k, 0 ≤ x k ∧ x k ≤ 1 :=
  ⟨fun h k => h k (Set.mem_univ k), fun h k _ => h k⟩

theorem cube_convex : Convex ℝ cube := convex_pi (fun _ _ => convex_Icc 0 1)

theorem upd_cube (x : ℕ → ℝ) (hx : x ∈ cube) (k : ℕ) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    Function.update x k c ∈ cube := by
  rw [mem_cube] at hx ⊢
  intro l
  rw [Function.update_apply]
  split_ifs
  · exact ⟨h0, h1⟩
  · exact hx l

theorem seg_joined (S : Set (ℕ → ℝ)) (x y : ℕ → ℝ) (hx : x ∈ cube) (hy : y ∈ cube)
    (hz : ∀ z ∈ segment ℝ x y, z ∉ S) : JoinedIn (cube \ S) x y :=
  JoinedIn.of_segment_subset (fun z hzs => ⟨cube_convex.segment_subset hx hy hzs, hz z hzs⟩)

theorem avoid (S : Set (ℕ → ℝ)) (i : ℕ) (a : ℝ) (ha : ∀ x ∈ S, x i = a) (x y : ℕ → ℝ) (c : ℝ)
    (hx : x i = c) (hy : y i = c) (hc : c ≠ a) : ∀ z ∈ segment ℝ x y, z ∉ S := by
  rintro z ⟨s, t, hs, ht, hst, rfl⟩ hzS
  have h := ha _ hzS
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy] at h
  apply hc
  calc c = (s + t) * c := by rw [hst, one_mul]
    _ = a := by rw [add_mul]; exact h

theorem exists_ne (a : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ c ≠ a := by
  by_cases h : a = 0
  · exact ⟨1, zero_le_one, le_refl _, by rw [h]; exact one_ne_zero⟩
  · exact ⟨0, le_refl _, zero_le_one, fun e => h e.symm⟩

def hub (i j : ℕ) (ci cj : ℝ) : ℕ → ℝ := fun k => if k = i then ci else if k = j then cj else 0

theorem hub_i (i j : ℕ) (ci cj : ℝ) : hub i j ci cj i = ci := if_pos rfl

theorem hub_mem (i j : ℕ) (ci cj : ℝ) (h0 : 0 ≤ ci) (h1 : ci ≤ 1) (h2 : 0 ≤ cj) (h3 : cj ≤ 1) :
    hub i j ci cj ∈ cube := by
  rw [mem_cube]
  intro k
  show 0 ≤ (if k = i then ci else if k = j then cj else (0 : ℝ)) ∧
    (if k = i then ci else if k = j then cj else (0 : ℝ)) ≤ 1
  split_ifs
  · exact ⟨h0, h1⟩
  · exact ⟨h2, h3⟩
  · exact ⟨le_refl _, zero_le_one⟩

theorem key (S : Set (ℕ → ℝ)) (i j : ℕ) (hij : i ≠ j) (a : ℝ) (ha : ∀ x ∈ S, x i = a)
    (b : ℝ) (hb : ∀ x ∈ S, x j = b) : IsPathConnected (cube \ S) := by
  obtain ⟨ci, hci0, hci1, hcia⟩ := exists_ne a
  obtain ⟨cj, hcj0, hcj1, hcjb⟩ := exists_ne b
  have hubQ : hub i j ci cj ∈ cube := hub_mem i j ci cj hci0 hci1 hcj0 hcj1
  have hubi : hub i j ci cj i = ci := hub_i i j ci cj
  have hubS : hub i j ci cj ∉ S := fun h => hcia (hubi.symm.trans (ha _ h))
  refine ⟨hub i j ci cj, ⟨hubQ, hubS⟩, ?_⟩
  intro p hp
  apply JoinedIn.symm
  obtain ⟨hpQ, hpS⟩ := hp
  by_cases hpa : p i = a
  · have q1 : Function.update p i ci ∈ cube := upd_cube p hpQ i ci hci0 hci1
    have q2 : Function.update (Function.update p i ci) j cj ∈ cube :=
      upd_cube _ q1 j cj hcj0 hcj1
    have e1 : Function.update p i ci i = ci := by rw [Function.update_apply, if_pos rfl]
    have e2 : Function.update (Function.update p i ci) j cj i = ci := by
      rw [Function.update_apply, if_neg hij, e1]
    have s1 : JoinedIn (cube \ S) p (Function.update p i ci) := by
      apply seg_joined S _ _ hpQ q1
      rintro z ⟨s, t, hs, ht, hst, rfl⟩ hzS
      have h := ha _ hzS
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1, hpa] at h
      have h2 : t * (ci - a) = 0 := by linear_combination h - a * hst
      have ht0 : t = 0 := by
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact h3
        · exact absurd (sub_eq_zero.mp h3) hcia
      have hs1 : s = 1 := by rw [ht0, add_zero] at hst; exact hst
      apply hpS
      rw [hs1, ht0, one_smul, zero_smul, add_zero] at hzS
      exact hzS
    have s2 : JoinedIn (cube \ S) (Function.update p i ci)
        (Function.update (Function.update p i ci) j cj) :=
      seg_joined S _ _ q1 q2 (avoid S i a ha _ _ ci e1 e2 hcia)
    have s3 : JoinedIn (cube \ S) (Function.update (Function.update p i ci) j cj)
        (hub i j ci cj) :=
      seg_joined S _ _ q2 hubQ (avoid S i a ha _ _ ci e2 hubi hcia)
    exact (s1.trans s2).trans s3
  · have q1 : Function.update p j cj ∈ cube := upd_cube p hpQ j cj hcj0 hcj1
    have q2 : Function.update (Function.update p j cj) i ci ∈ cube :=
      upd_cube _ q1 i ci hci0 hci1
    have e1 : Function.update p j cj i = p i := by rw [Function.update_apply, if_neg hij]
    have e1j : Function.update p j cj j = cj := by rw [Function.update_apply, if_pos rfl]
    have e2 : Function.update (Function.update p j cj) i ci i = ci := by
      rw [Function.update_apply, if_pos rfl]
    have e2j : Function.update (Function.update p j cj) i ci j = cj := by
      rw [Function.update_apply, if_neg (fun e => hij e.symm), e1j]
    have s1 : JoinedIn (cube \ S) p (Function.update p j cj) :=
      seg_joined S _ _ hpQ q1 (avoid S i a ha p _ (p i) rfl e1 hpa)
    have s2 : JoinedIn (cube \ S) (Function.update p j cj)
        (Function.update (Function.update p j cj) i ci) :=
      seg_joined S _ _ q1 q2 (avoid S j b hb _ _ cj e1j e2j hcjb)
    have s3 : JoinedIn (cube \ S) (Function.update (Function.update p j cj) i ci)
        (hub i j ci cj) :=
      seg_joined S _ _ q2 hubQ (avoid S i a ha _ _ ci e2 hubi hcia)
    exact (s1.trans s2).trans s3

end OMA.MO135393

theorem OMA.solution : type_of% @OMA.S_mo_135393.main := by
  rintro S i j hij ⟨a, ha⟩ ⟨b, hb⟩
  exact OMA.MO135393.key S i j hij a ha b hb
