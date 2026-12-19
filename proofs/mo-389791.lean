import OMAStatements.S_mo_389791
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389791.main := by
  intro V _ _ L vac h h0 h1 hspan b
  set W := Submodule.span ℂ {v | ∃ (n : ℕ) (a : V),
        v = (L (n+3) + (2 : ℂ) • L (n+2) + L (n+1)) a} with hW
  have hT : ∀ n k1 k2 k3 : ℕ, k1 = n + 3 → k2 = n + 2 → k3 = n + 1 → ∀ a : V,
      L k1 a + (2 : ℂ) • L k2 a + L k3 a ∈ W := by
    intro n k1 k2 k3 e1 e2 e3 a
    subst e1 e2 e3
    exact Submodule.subset_span ⟨n, a, by simp⟩
  have hc : ∀ m n k : ℕ, k = n + m → ∀ a : V,
      L m (L n a) = L n (L m a) + ((n : ℂ) - m) • L k a := by
    intro m n k e a
    subst e
    rw [← h]; abel
  -- step 1: (L 2 + L 1) preserves W
  have stepE : ∀ w ∈ W, L 2 w + L 1 w ∈ W := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, a, rfl⟩ := hx
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
      have e1 := hc 2 (n+3) (n+5) (by omega) a
      have e2 := hc 2 (n+2) (n+4) (by omega) a
      have e3 := hc 2 (n+1) (n+3) (by omega) a
      have e4 := hc 1 (n+3) (n+4) (by omega) a
      have e5 := hc 1 (n+2) (n+3) (by omega) a
      have e6 := hc 1 (n+1) (n+2) (by omega) a
      have key : L 2 (L (n + 3) a) + (2 : ℂ) • L 2 (L (n + 2) a) + L 2 (L (n + 1) a) +
          (L 1 (L (n + 3) a) + (2 : ℂ) • L 1 (L (n + 2) a) + L 1 (L (n + 1) a)) =
          (L (n+3) (L 2 a + L 1 a) + (2 : ℂ) • L (n+2) (L 2 a + L 1 a) +
            L (n+1) (L 2 a + L 1 a)) +
          (n : ℂ) • (L (n+4) a + (2 : ℂ) • L (n+3) a + L (n+2) a) +
          ((n : ℂ) + 1) • (L (n+5) a + (2 : ℂ) • L (n+4) a + L (n+3) a) := by
        rw [e1, e2, e3, e4, e5, e6]
        simp only [map_add]
        push_cast
        module
      rw [key]
      refine add_mem (add_mem ?_ (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)
      · exact hT n _ _ _ rfl rfl rfl _
      · exact hT (n+1) _ _ _ (by omega) (by omega) (by omega) _
      · exact hT (n+2) _ _ _ (by omega) (by omega) (by omega) _
    | zero => simp
    | add x y _ _ hx hy =>
      have := add_mem hx hy
      simp only [map_add]
      convert this using 1
      abel
    | smul c x _ hx =>
      have := Submodule.smul_mem W c hx
      simp only [map_smul]
      rwa [smul_add] at this
  -- step 2: reduction of L (m+1) modulo W
  have step2 : ∀ m : ℕ, ∀ v : V, L (m+1) v - ((-1 : ℂ) ^ (m+1) * m) • L 2 v -
      ((-1 : ℂ) ^ (m+1) * ((m : ℂ) - 1)) • L 1 v ∈ W := by
    have aux : ∀ m : ℕ, (∀ v : V, L (m+1) v - ((-1 : ℂ) ^ (m+1) * m) • L 2 v -
        ((-1 : ℂ) ^ (m+1) * ((m : ℂ) - 1)) • L 1 v ∈ W) ∧
        (∀ v : V, L (m+1+1) v - ((-1 : ℂ) ^ (m+1+1) * ((m+1 : ℕ) : ℂ)) • L 2 v -
        ((-1 : ℂ) ^ (m+1+1) * (((m+1 : ℕ) : ℂ) - 1)) • L 1 v ∈ W) := by
      intro m
      induction m with
      | zero =>
        constructor
        · intro v
          have : L (0+1) v - ((-1 : ℂ) ^ (0+1) * ((0:ℕ):ℂ)) • L 2 v -
              ((-1 : ℂ) ^ (0+1) * (((0:ℕ) : ℂ) - 1)) • L 1 v = 0 := by
            simp
          rw [this]; exact zero_mem _
        · intro v
          have : L (0+1+1) v - ((-1 : ℂ) ^ (0+1+1) * (((0+1:ℕ)) : ℂ)) • L 2 v -
              ((-1 : ℂ) ^ (0+1+1) * ((((0+1:ℕ)) : ℂ) - 1)) • L 1 v = 0 := by
            simp
          rw [this]; exact zero_mem _
      | succ m ih =>
        refine ⟨ih.2, fun v => ?_⟩
        have hA := ih.1 v
        have hB := ih.2 v
        have hTm := hT m (m+1+1+1) (m+1+1) (m+1) (by omega) (by omega) rfl v
        have key : L (m+1+1+1) v - ((-1 : ℂ) ^ (m+1+1+1) * (((m+1+1:ℕ)) : ℂ)) • L 2 v -
            ((-1 : ℂ) ^ (m+1+1+1) * ((((m+1+1:ℕ)) : ℂ) - 1)) • L 1 v =
            (L (m+1+1+1) v + (2 : ℂ) • L (m+1+1) v + L (m+1) v) -
            (2 : ℂ) • (L (m+1+1) v - ((-1 : ℂ) ^ (m+1+1) * ((m+1 : ℕ) : ℂ)) • L 2 v -
              ((-1 : ℂ) ^ (m+1+1) * (((m+1 : ℕ) : ℂ) - 1)) • L 1 v) -
            (L (m+1) v - ((-1 : ℂ) ^ (m+1) * m) • L 2 v -
              ((-1 : ℂ) ^ (m+1) * ((m : ℂ) - 1)) • L 1 v) := by
          push_cast
          module
        rw [key]
        exact sub_mem (sub_mem hTm (Submodule.smul_mem _ _ hB)) hA
    exact fun m => (aux m).1
  -- step 3: induction on monomials
  let mono : List ℕ → V := fun ns => ns.foldr (fun n v => L (n+1) v) vac
  let S : ℕ → Submodule ℂ V := fun k => Submodule.span ℂ {v | ∃ ms : List ℕ, ms.length = k ∧ v = mono ms}
  have monoS : ∀ ms : List ℕ, mono ms ∈ S ms.length := fun ms =>
    Submodule.subset_span ⟨ms, rfl, rfl⟩
  have mapS : ∀ n k : ℕ, ∀ v ∈ S k, L (n+1) v ∈ S (k+1) := by
    intro n k v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ms, hms, rfl⟩ := hx
      have := monoS (n :: ms)
      rw [List.length_cons, hms] at this
      exact this
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have L1S : ∀ ms : List ℕ, L 1 (mono ms) ∈ S ms.length := by
    intro ms
    induction ms with
    | nil => simp [mono, h1]
    | cons n ms ih =>
      have e : L 1 (mono (n :: ms)) = L (n+1) (L 1 (mono ms)) + ((n : ℂ)) • mono ((n+1) :: ms) := by
        show L 1 (L (n+1) (mono ms)) = _
        rw [hc 1 (n+1) (n+2) (by omega)]
        push_cast
        congr 1
        rw [add_sub_cancel_right]
        rfl
      rw [e]
      refine add_mem (mapS n _ _ ih) (Submodule.smul_mem _ _ ?_)
      simpa using monoS ((n+1) :: ms)
  have main : ∀ k : ℕ, ∀ v ∈ S k, L 1 v + L 0 v ∈ W := by
    intro k
    induction k with
    | zero =>
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨ms, hms, rfl⟩ := hx
        rw [List.length_eq_zero_iff] at hms
        subst hms
        simp [mono, h0, h1]
      | zero => simp
      | add x y _ _ hx hy =>
        have := add_mem hx hy
        simp only [map_add]
        convert this using 1
        abel
      | smul c x _ hx =>
        have := Submodule.smul_mem W c hx
        simp only [map_smul]
        rwa [smul_add] at this
    | succ k ih =>
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨ms, hms, rfl⟩ := hx
        obtain ⟨n, ms', rfl⟩ : ∃ n ms', ms = n :: ms' := by
          cases ms with
          | nil => simp at hms
          | cons n ms' => exact ⟨n, ms', rfl⟩
        have hlen : ms'.length = k := by simpa using hms
        set c := mono ms' with hcdef
        have hDc : L 1 c + L 0 c ∈ W := ih c (hlen ▸ monoS ms')
        have hD1 : L 1 (L 1 c) + L 0 (L 1 c) ∈ W := ih _ (hlen ▸ L1S ms')
        have hE := stepE _ hDc
        have R1 := step2 n (L 1 c + L 0 c)
        have R2 := step2 (n+1) c
        have R3 := step2 n c
        have f1 := hc 1 (n+1) (n+2) (by omega) c
        have f2 := hc 0 (n+1) (n+1) (by omega) c
        have f3 := hc 0 1 1 (by omega) c
        have key : L 1 (mono (n :: ms')) + L 0 (mono (n :: ms')) =
            (L (n+1) (L 1 c + L 0 c) - ((-1 : ℂ) ^ (n+1) * n) • L 2 (L 1 c + L 0 c) -
              ((-1 : ℂ) ^ (n+1) * ((n : ℂ) - 1)) • L 1 (L 1 c + L 0 c)) +
            ((-1 : ℂ) ^ (n+1) * n) • (L 2 (L 1 c + L 0 c) + L 1 (L 1 c + L 0 c)) +
            (n : ℂ) • (L (n+1+1) c - ((-1 : ℂ) ^ (n+1+1) * ((n+1 : ℕ) : ℂ)) • L 2 c -
              ((-1 : ℂ) ^ (n+1+1) * (((n+1 : ℕ) : ℂ) - 1)) • L 1 c) +
            ((n : ℂ) + 1) • (L (n+1) c - ((-1 : ℂ) ^ (n+1) * n) • L 2 c -
              ((-1 : ℂ) ^ (n+1) * ((n : ℂ) - 1)) • L 1 c) -
            ((-1 : ℂ) ^ (n+1)) • (L 1 (L 1 c) + L 0 (L 1 c)) := by
          show L 1 (L (n+1) c) + L 0 (L (n+1) c) = _
          rw [f1, f2, f3]
          simp only [map_add]
          push_cast
          module
        rw [key]
        refine sub_mem (add_mem (add_mem (add_mem R1 (Submodule.smul_mem _ _ hE))
          (Submodule.smul_mem _ _ R2)) (Submodule.smul_mem _ _ R3)) (Submodule.smul_mem _ _ hD1)
      | zero => simp
      | add x y _ _ hx hy =>
        have := add_mem hx hy
        simp only [map_add]
        convert this using 1
        abel
      | smul c x _ hx =>
        have := Submodule.smul_mem W c hx
        simp only [map_smul]
        rwa [smul_add] at this
  have hb : b ∈ Submodule.span ℂ (Set.range mono) := by
    have : Submodule.span ℂ (Set.range mono) = ⊤ := hspan
    rw [this]; trivial
  rw [LinearMap.add_apply]
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ms, rfl⟩ := hx
    exact main ms.length _ (monoS ms)
  | zero => simp
  | add x y _ _ hx hy =>
    have := add_mem hx hy
    simp only [map_add]
    convert this using 1
    abel
  | smul c x _ hx =>
    have := Submodule.smul_mem W c hx
    simp only [map_smul]
    rwa [smul_add] at this
