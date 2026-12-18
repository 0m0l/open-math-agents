import FormalConjectures.GreensOpenProblems.«14»

-- Credit: @bigdegenenergy. The bit certificate and AP extraction argument
-- are adapted from @KoaOkano's reduction Green14.W_3_17.R2.

open Set Green14

namespace OMA.R_Green14_W_3_17_R3

/-- Bit `i` is the color of position `i+1`, with set bits denoting red.
For each progression the certificate supplies a bit opposite to the forbidden color. -/
def H1 : Prop :=
  ∀ (b : Bool) (a d : Fin 278), 0 < d.val →
    a.val + ((if b then 17 else 3) - 1) * d.val < 278 →
    ∃ t : Fin (if b then 17 else 3),
      (0x2041100204100c00a04050080050000803300400028004028081400c0208100220810 : ℕ).testBit
        (a.val + t.val * d.val) = b

/-- The remaining upper bound: every coloring of `[1,279]` has a red 3-AP
or a blue 17-AP. -/
def H2 : Prop := 279 ∈ mixedMonoAPGuaranteeSet 3 17

/-- Extract a positive step and zero-based start from a monochromatic AP. -/
lemma extract_progression {N k : ℕ} (hk : 2 ≤ k) (q : ℕ → Fin 2) (col : Fin 2)
    (h : ∃ s : Finset (Icc 1 N), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, q (x.val - 1) = col) :
    ∃ a d : Fin N, 0 < d.val ∧ a.val + (k - 1) * d.val < N ∧
      ∀ i : Fin k, q (a.val + i.val * d.val) = col := by
  obtain ⟨s, ⟨a, d, hcard, hset⟩, hc⟩ := h
  have term (i : ℕ) (hi : i < k) :
      ∃ x ∈ s, (x : ℕ) = a + i * d := by
    change a + i * d ∈ ({(x : ℕ) | x ∈ s} : Set ℕ)
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  obtain ⟨x₀, -, hx₀⟩ := term 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hx₀
  obtain ⟨x₁, -, hx₁⟩ := term (k - 1) (by omega)
  have ha : 1 ≤ a := hx₀ ▸ x₀.property.1
  have hb : a + (k - 1) * d ≤ N := hx₁ ▸ x₁.property.2
  have hpos : 0 < d := by
    by_contra! hz
    have hd : d = 0 := by omega
    have heq : ({(x : ℕ) | x ∈ s} : Set ℕ) = {a} := by
      rw [hset]
      ext z
      simp only [hd, nsmul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    have hone : (k : ℕ∞) = 1 := by rw [← hcard, heq]; simp
    have : k = 1 := by exact_mod_cast hone
    omega
  have hd' : d ≤ (k - 1) * d := by
    simpa using Nat.mul_le_mul_right d (show 1 ≤ k - 1 by omega)
  refine ⟨⟨a - 1, by omega⟩, ⟨d, by omega⟩, hpos, ?_, ?_⟩
  · change a - 1 + (k - 1) * d < N
    omega
  · intro i
    obtain ⟨x, hx, hval⟩ := term i.val i.isLt
    have he := hc x hx
    change q (a - 1 + i.val * d) = col
    convert he using 2 <;> omega

/-- Transport a monochromatic AP along the inclusion of initial intervals. -/
private lemma transport_ap {M N k : ℕ} (hMN : M ≤ N) (c : Icc 1 N → Fin 2)
    (b : Fin 2)
    (h : ∃ s : Finset (Icc 1 M), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, c ⟨x.val, x.property.1, x.property.2.trans hMN⟩ = b) :
    ∃ t : Finset (Icc 1 N), ({(x : ℕ) | x ∈ t}).IsAPOfLength k ∧
      ∀ x ∈ t, c x = b := by
  let e : Icc 1 M ↪ Icc 1 N :=
    ⟨fun x ↦ ⟨x.val, x.property.1, x.property.2.trans hMN⟩,
      fun _ _ eq ↦ Subtype.ext (congrArg (fun z : Icc 1 N ↦ z.val) eq)⟩
  obtain ⟨s, hsAP, hsColor⟩ := h
  have hsets : ({(x : ℕ) | x ∈ s.map e} : Set ℕ) = {(x : ℕ) | x ∈ s} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩
  refine ⟨s.map e, hsets.symm ▸ hsAP, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  exact hsColor y hy

private lemma guarantee_upward {M N : ℕ} (hMN : M ≤ N)
    (hM : M ∈ mixedMonoAPGuaranteeSet 3 17) : N ∈ mixedMonoAPGuaranteeSet 3 17 := by
  intro c
  rcases hM (fun x ↦ c ⟨x.val, x.property.1, x.property.2.trans hMN⟩) with hr | hb
  · exact Or.inl (transport_ap hMN c 0 hr)
  · exact Or.inr (transport_ap hMN c 1 hb)

private lemma certificate_avoids (cert : H1) : 278 ∉ mixedMonoAPGuaranteeSet 3 17 := by
  let q (i : ℕ) : Fin 2 :=
    if (0x2041100204100c00a04050080050000803300400028004028081400c0208100220810 : ℕ).testBit i
      then 0 else 1
  intro h
  rcases h (fun x ↦ q (x.val - 1)) with hr | hb
  · obtain ⟨a, d, hd, hbound, hc⟩ := extract_progression (by decide : 2 ≤ 3) q 0 hr
    obtain ⟨i, hi⟩ := cert false a d hd hbound
    have hval := hc i
    simp [q, hi] at hval
  · obtain ⟨a, d, hd, hbound, hc⟩ := extract_progression (by decide : 2 ≤ 17) q 1 hb
    obtain ⟨i, hi⟩ := cert true a d hd hbound
    have hval := hc i
    simp [q, hi] at hval

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
/-- Only the lower-bound hypothesis is discharged by computation. -/
lemma certificate_checked : H1 := by
  let k (b : Bool) : ℕ := if b then 17 else 3
  let p (b : Bool) (a d t : ℕ) : Bool :=
    (0x2041100204100c00a04050080050000803300400028004028081400c0208100220810 : ℕ).testBit
      (a + t * d) == b
  have check : ([false, true] : List Bool).all (fun b ↦
      (List.range (277 / (k b - 1) + 1)).all (fun d ↦
        if d = 0 then true else
          (List.range (278 - (k b - 1) * d)).all (fun a ↦
            (List.range (k b)).any (p b a d)))) = true := by
    dsimp only [k, p]
    decide +kernel
  intro b a d hd he
  have hb : b ∈ ([false, true] : List Bool) := by cases b <;> simp
  have hd' : d.val < 277 / (k b - 1) + 1 := by
    cases b <;> simp [k] <;> simp at he <;> omega
  have ha' : a.val < 278 - (k b - 1) * d.val := by
    change a.val + (k b - 1) * d.val < 278 at he
    omega
  have hdcheck := List.all_eq_true.mp (List.all_eq_true.mp check b hb)
    d.val (List.mem_range.mpr hd')
  rw [if_neg (Nat.ne_of_gt hd)] at hdcheck
  have v := List.all_eq_true.mp hdcheck a.val (List.mem_range.mpr ha')
  obtain ⟨t, ht, hbit⟩ := List.any_eq_true.mp v
  exact ⟨⟨t, List.mem_range.mp ht⟩, by simpa [p] using hbit⟩

/-- The certificate rules out every smaller guarantee by interval inclusion;
`H2` supplies a guarantee at 279 itself. -/
theorem main : H1 → H2 → type_of% @Green14.W_3_17 := by
  intro cert upper
  change 279 ∈ mixedMonoAPGuaranteeSet 3 17 at upper
  change sInf (mixedMonoAPGuaranteeSet 3 17) = 279
  apply le_antisymm (Nat.sInf_le upper)
  apply le_csInf ⟨279, upper⟩
  intro n hn
  by_contra! hlt
  exact certificate_avoids cert (guarantee_upward (by omega : n ≤ 278) hn)

end OMA.R_Green14_W_3_17_R3
