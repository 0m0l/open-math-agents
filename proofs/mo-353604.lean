import OMAStatements.S_mo_353604
open OMA.S_mo_353604 Set
namespace FluxSpectrum
/- Equal-range enumeration proof adapted from wiki #359992,
MO509849Proof.strictMono_eq_of_same_range (proofs/mo-509849.lean);
the ordered values here are real. The constant transformed spectrum was
observed in the previous desk note #632599. -/
private lemma strictMono_eq_of_same_range {f g : ℕ → ℝ}
    (hf : StrictMono f) (hg : StrictMono g)
    (hrange : ∀ i : ℝ, (∃ k, f k = i) ↔ (∃ k, g k = i)) :
    ∀ k : ℕ, f k = g k := by
  intro k
  induction k with
  | zero =>
    obtain ⟨j₁, hj₁⟩ := (hrange (f 0)).mp ⟨0, rfl⟩
    obtain ⟨j₂, hj₂⟩ := (hrange (g 0)).mpr ⟨0, rfl⟩
    have h1 : g 0 ≤ f 0 := hj₁ ▸ hg.monotone (Nat.zero_le j₁)
    have h2 : f 0 ≤ g 0 := hj₂ ▸ hf.monotone (Nat.zero_le j₂)
    exact le_antisymm h2 h1
  | succ k ih =>
    obtain ⟨j₁, hj₁⟩ := (hrange (f (k + 1))).mp ⟨k + 1, rfl⟩
    obtain ⟨j₂, hj₂⟩ := (hrange (g (k + 1))).mpr ⟨k + 1, rfl⟩
    have hkj₁ : k < j₁ := hg.lt_iff_lt.mp (by rw [hj₁, ← ih]; exact hf (Nat.lt_succ_self k))
    have hkj₂ : k < j₂ := hf.lt_iff_lt.mp (by rw [hj₂, ih]; exact hg (Nat.lt_succ_self k))
    have h1 : g (k + 1) ≤ f (k + 1) := hj₁ ▸ hg.monotone (Nat.succ_le_of_lt hkj₁)
    have h2 : f (k + 1) ≤ g (k + 1) := hj₂ ▸ hf.monotone (Nat.succ_le_of_lt hkj₂)
    exact le_antisymm h2 h1

private theorem rotate {a b A c L : ℝ} {p q w : ℝ → ℝ} (hab : a < b)
    (hA : 0 < A) (hL : c+L ≠ 0)
    (hw : ∀ x ∈ Icc a b, 0 < w x ∧ p x*w x=A ∧ q x=c*w x)
    (d : Bool) (he : Eigen p q w a b L d) : Eigen p q w a b L (!d) := by
  obtain ⟨y,v,⟨x,hx,hy⟩,hd,hbc⟩ := he
  let k := (c+L)*A
  have hk : k ≠ 0 := mul_ne_zero hL hA.ne'
  refine ⟨v,fun x => -k*y x,?_,?_,?_⟩
  · by_contra! hz
    have hv0 : HasDerivWithinAt v 0 (Icc a b) x :=
      (hasDerivWithinAt_const x (Icc a b) (0:ℝ)).congr_of_mem hz hx
    have hu := uniqueDiffOn_Icc hab x hx
    have heq := (hv0.derivWithin hu).symm.trans ((hd x hx).2.derivWithin hu)
    obtain ⟨hwpos,_,hq⟩ := hw x hx
    have hn : q x+L*w x ≠ 0 := by rw [hq,← add_mul]; exact mul_ne_zero hL hwpos.ne'
    exact (mul_ne_zero (neg_ne_zero.mpr hn) hy) heq.symm
  · intro x hx
    obtain ⟨_,hpw,hq⟩ := hw x hx
    have hp : p x ≠ 0 := fun he => by rw [he,zero_mul] at hpw; linarith
    have heq : q x+L*w x = k/p x := by
      apply (eq_div_iff hp).2
      rw [hq]
      calc
        _ = (c+L)*(p x*w x) := by ring
        _ = k := by rw [hpw]
    constructor
    · apply (hd x hx).2.congr_deriv
      rw [heq]; ring
    · apply ((hd x hx).1.const_mul (-k)).congr_deriv
      rw [heq]; ring
  · cases d <;> simp_all

theorem shifted_equality {a b A c : ℝ} {p q w : ℝ → ℝ} (hab : a < b)
    (hA : 0 < A) (hc : 0 < c)
    (hw : ∀ x ∈ Icc a b, 0 < w x ∧ p x*w x=A ∧ q x=c*w x)
    (D N : ℕ → ℝ) (hD : StrictMono D) (hN : StrictMono N) (hpos : 0 < D 0)
    (de : ∀ L, Eigen p q w a b L true ↔ L ∈ range D)
    (ne : ∀ L, Eigen p q w a b L false ↔ L ∈ range N) : ∀ i, N (i+1) = D i := by
  have hex : Eigen p q w a b (-c) false := by
    refine ⟨fun _ => 1,fun _ => 0,⟨a,⟨le_rfl,hab.le⟩,one_ne_zero⟩,?_,by simp⟩
    intro x hx
    have hq := (hw x hx).2.2
    simp [hq]
    exact ⟨hasDerivWithinAt_const _ _ _,hasDerivWithinAt_const _ _ _⟩
  let f : ℕ → ℝ := Nat.rec (-c) (fun i _ => D i)
  have hs : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    cases n with
    | zero => change -c < D 0; linarith
    | succ n => exact hD (Nat.lt_succ_self _)
  have hsame (L : ℝ) : (∃ k, f k = L) ↔ (∃ k, N k = L) := by
    constructor
    · rintro ⟨k,rfl⟩
      cases k with
      | zero => exact (ne _).mp hex
      | succ k =>
        have hpos' : 0 < D k := hpos.trans_le (hD.monotone (Nat.zero_le _))
        exact (ne _).mp (rotate hab hA (by linarith : c + D k ≠ 0) hw true ((de _).mpr ⟨k,rfl⟩))
    · intro h
      by_cases he : L = -c
      · exact ⟨0,he.symm⟩
      · have hl : c+L ≠ 0 := by intro hh; apply he; linarith
        obtain ⟨k,hk⟩ := (de _).mp (rotate hab hA hl hw false ((ne _).mpr h))
        exact ⟨k+1,hk⟩
  intro i
  exact (strictMono_eq_of_same_range hs hN hsame (i+1)).symm
end FluxSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_353604.main := by
  intro a b A c p q w hab hA hc hw D N hD hN hpos de ne i
  exact (FluxSpectrum.shifted_equality hab hA hc hw D N hD hN hpos de ne i).le
