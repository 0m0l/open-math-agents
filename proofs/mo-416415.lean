import OMAStatements.S_mo_416415
import Mathlib.Analysis.Normed.Module.Connected

namespace OMA416415

open Set

private theorem wideExterior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (hd : 1 < Module.rank ℝ E) :
    IsPathConnected {x : E | R < ‖x‖} := by
  let f : ℝ × E → E := fun p => p.1 • p.2
  have hray : IsPathConnected (Ioi R) :=
    (convex_Ioi R).isPathConnected ⟨R + 1, by simp⟩
  have hs := isPathConnected_sphere hd (0 : E) (r := 1) zero_le_one
  have he : f '' (Ioi R ×ˢ Metric.sphere (0 : E) 1) = {x : E | R < ‖x‖} := by
    ext x
    constructor
    · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      change R < t at ht
      have hy' : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
      simpa [f, norm_smul, Real.norm_eq_abs, abs_of_pos (hR.trans ht), hy'] using ht
    · intro hx
      change R < ‖x‖ at hx
      have hn : 0 < ‖x‖ := hR.trans hx
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
      · simp [norm_smul, hn.ne']
      · simp [f, smul_smul, hn.ne']
  rw [← he]
  exact (hray.prod hs).image (continuous_fst.smul continuous_snd)

private theorem lineExterior (R : ℝ) :
    ∃ V W : Set (EuclideanSpace ℝ (Fin 1)), IsPathConnected V ∧ IsPathConnected W ∧
      {x | R < ‖x‖} = V ∪ W := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => t • e
  have he : ‖e‖ = 1 := by simp [e]
  have hf : Continuous f := continuous_id.smul continuous_const
  have hn (t : ℝ) : ‖f t‖ = |t| := by simp [f, norm_smul, Real.norm_eq_abs, he]
  refine ⟨f '' Iio (-R), f '' Ioi R,
    ((convex_Iio (-R)).isPathConnected ⟨-R - 1, by simp⟩).image hf,
    ((convex_Ioi R).isPathConnected ⟨R + 1, by simp⟩).image hf, ?_⟩
  ext x
  have hx : f (x 0) = x := by
    ext j
    fin_cases j
    simp [f, e]
  constructor
  · intro hm
    change R < ‖x‖ at hm
    rw [← hx, hn, lt_abs] at hm
    rcases hm with h | h
    · exact Or.inr ⟨x 0, h, hx⟩
    · refine Or.inl ⟨x 0, ?_, hx⟩
      change x 0 < -R
      linarith
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · change t < -R at ht
      change R < ‖f t‖
      rw [hn, lt_abs]
      exact Or.inr (by linarith)
    · change R < ‖f t‖
      rw [hn, lt_abs]
      exact Or.inl ht

private def encode {A B : Type*} (a : A) : List B → List (A ⊕ B)
  | [] => []
  | b :: l => Sum.inl a :: Sum.inr b :: encode a l

private theorem encode_length {A B : Type*} (a : A) (l : List B) :
    (encode a l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [encode, ih]; omega

private theorem encode_append {A B : Type*} (a : A) (l m : List B) :
    encode a (l ++ m) = encode a l ++ encode a m := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [encode, ih]

private theorem encode_injective {A B : Type*} (a : A) :
    Function.Injective (encode (B := B) a) := by
  intro l m h
  induction l generalizing m with
  | nil => cases m <;> simp_all [encode]
  | cons b l ih =>
    cases m with
    | nil => simp [encode] at h
    | cons c m =>
      simp only [encode, List.cons.injEq, Sum.inr.injEq, true_and] at h
      rw [h.1, ih h.2]

private def reduced {A B : Type*} [One A] [One B] (w : List (A ⊕ B)) : Prop :=
  (∀ x ∈ w, match x with | Sum.inl g => g ≠ 1 | Sum.inr h => h ≠ 1) ∧
    w.IsChain (fun x y => match x, y with
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True
      | _, _ => False)

private theorem encode_reduced {A B : Type*} [One A] [One B] {a : A} (ha : a ≠ 1)
    (l : List B) (hl : ∀ b ∈ l, b ≠ 1) : reduced (encode a l) := by
  induction l with
  | nil => simp [reduced, encode]
  | cons b l ih =>
    have hb := hl b (by simp)
    have h := ih (fun c hc => hl c (by simp [hc]))
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [encode, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact ha
      · exact hb
      · exact h.1 x hx
    · have hchain := h.2
      cases l <;> simp_all [encode, List.isChain_cons_cons]

private def adj {X : Type*} (u v : List X) : Prop :=
  u.dropLast = v ∨ v.dropLast = u ∨ (u.length = v.length ∧ u.dropLast = v.dropLast)

private theorem take_dropLast_eq {X : Type*} (u : List X) {k : ℕ} (h : k < u.length) :
    u.dropLast.take k = u.take k := by
  rw [List.dropLast_eq_take, List.take_take]
  congr 1
  omega

private theorem take_of_adj {X : Type*} {u v : List X} {k : ℕ}
    (hu : k < u.length) (hv : k < v.length) (h : adj u v) : u.take k = v.take k := by
  rcases h with h | h | ⟨_, h⟩
  · rw [← take_dropLast_eq u hu, h]
  · rw [← take_dropLast_eq v hv, h]
  · rw [← take_dropLast_eq u hu, ← take_dropLast_eq v hv, h]

private theorem take_of_chain {X : Type*} {k : ℕ} {u v : List X} {p : List (List X)}
    (hh : p.head? = some u) (hl : p.getLast? = some v) (hc : p.IsChain adj)
    (hk : ∀ w ∈ p, k < w.length) : u.take k = v.take k := by
  induction p generalizing u with
  | nil => simp at hh
  | cons x p ih =>
    simp at hh
    subst x
    cases p with
    | nil => simpa using congrArg (Option.map (List.take k)) hl
    | cons y p =>
      obtain ⟨hxy, hp⟩ := List.isChain_cons_cons.mp hc
      exact (take_of_adj (hk u (by simp)) (hk y (by simp)) hxy).trans
        (ih rfl (by simpa using hl) hp (fun w hw => hk w (by simp [hw])))

private theorem append_path {X : Type*} {k : ℕ} (u l : List X) (hu : k < u.length) :
    ∃ p : List (List X), p.head? = some u ∧ p.getLast? = some (u ++ l) ∧
      p.IsChain adj ∧ ∀ v ∈ p, k < v.length := by
  induction l generalizing u with
  | nil => exact ⟨[u], by simp, by simp, by simp [hu]⟩
  | cons x l ih =>
    obtain ⟨p, hh, hl, hc, hk⟩ := ih (u ++ [x]) (by simp; omega)
    cases p with
    | nil => simp at hh
    | cons v p =>
      simp at hh
      subst v
      refine ⟨u :: (u ++ [x]) :: p, rfl, ?_, ?_, ?_⟩
      · simpa [List.append_assoc] using hl
      · exact List.isChain_cons_cons.mpr ⟨Or.inr (Or.inl (by simp)), hc⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hu
        · exact hk w hw

end OMA416415

open Set OMA416415

theorem OMA.solution : type_of% @OMA.S_mo_416415.main := by
  constructor
  · intro d F _ _ hF C hC
    obtain ⟨b, hb⟩ := (hC.image (continuous_norm.comp continuous_fst)).bddAbove
    let R : ℝ := max 1 b
    have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨R, hR, ?_, ?_⟩
    · intro p hp
      exact (hb ⟨p, hp, rfl⟩).trans (le_max_right _ _)
    · refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        ext p
        have hz : p.1 = 0 := by
          ext j
          exact Fin.elim0 j
        simp [hz, hR.le]
      · rintro rfl
        obtain ⟨V, W, hV, hW, he⟩ := lineExterior R
        refine ⟨V ×ˢ univ, W ×ˢ univ, hV.prod hF, hW.prod hF, ?_⟩
        ext p
        simpa using Set.ext_iff.mp he p.1
      · intro hd
        have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) :=
          Module.one_lt_rank_of_one_lt_finrank
            (by simpa only [finrank_euclideanSpace_fin] using (Nat.lt_of_succ_le hd))
        have h := (wideExterior hR hrank).prod hF
        convert h using 1
        ext p
        simp
  · classical
    intro A B _ _ a ha b₁ b₂ hb₁ hb₂ hbne
    dsimp only
    intro N
    let base (i : Fin N) : List B := List.replicate i.val b₂ ++ List.replicate (N - i.val) b₁
    let w (i : Fin N) := encode a (base i ++ [b₁])
    have hbaseLen (i : Fin N) : (base i).length = N := by
      simp [base, Nat.add_sub_of_le i.isLt.le]
    have hbaseNontrivial (i : Fin N) (b : B) (h : b ∈ base i ++ [b₁]) : b ≠ 1 := by
      rcases List.mem_append.mp h with h | h
      · dsimp [base] at h
        rcases List.mem_append.mp h with h | h
        · exact (List.eq_of_mem_replicate h).trans_ne hb₂
        · exact (List.eq_of_mem_replicate h).trans_ne hb₁
      · simpa using (List.mem_singleton.mp h).trans_ne hb₁
    have hwLen (i : Fin N) : (w i).length = 2 * (N + 1) := by
      simp [w, encode_length, hbaseLen]
    have hprefix (i : Fin N) : (w i).take (2 * N) = encode a (base i) := by
      have hlen : (encode a (base i)).length = 2 * N := by simp [encode_length, hbaseLen]
      dsimp [w]
      rw [encode_append, ← hlen]
      simp [List.take_append]
    have hcount (i : Fin N) : (base i).count b₂ = i.val := by
      simp [base, List.count_append, List.count_replicate, hbne]
    refine ⟨2 * N, w, ?_, ?_, ?_⟩
    · intro i
      exact ⟨encode_reduced ha _ (hbaseNontrivial i), by rw [hwLen]; omega⟩
    · intro i j hij p _ hh hl hc
      by_contra h
      have hk (u : List (A ⊕ B)) (hu : u ∈ p) : 2 * N < u.length := by
        have hn : ¬ u.length ≤ 2 * N + 1 := fun hn => h ⟨u, hu, hn⟩
        omega
      have he := take_of_chain hh hl hc hk
      rw [hprefix, hprefix] at he
      have he' := congrArg (List.count b₂) (encode_injective a he)
      rw [hcount, hcount] at he'
      exact hij (Fin.ext he')
    · intro i
      let f (n : ℕ) := w i ++ encode a (List.replicate n b₁)
      have hf : Function.Injective f := by
        intro n m h
        have he := congrArg List.length h
        simp [f, encode_length] at he
        omega
      apply (infinite_range_of_injective hf).mono
      rintro v ⟨n, rfl⟩
      refine ⟨?_, append_path (w i) _ (k := 2 * N + 1) (by rw [hwLen]; omega)⟩
      change reduced (w i ++ encode a (List.replicate n b₁))
      dsimp [w]
      rw [← encode_append]
      apply encode_reduced ha
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hbaseNontrivial i b hb
      · exact (List.eq_of_mem_replicate hb).trans_ne hb₁
