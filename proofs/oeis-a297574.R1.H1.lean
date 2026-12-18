import OMAReductions.R_oeis_a297574_R1

-- Credit: @anuragbhatnagar
namespace OMA.LucasReturn

open Function

private def images {G : Type*} [AddCommGroup G] (f : G →+ G) : ℕ → AddSubgroup G
  | 0 => ⊤
  | k + 1 => (images f k).map f

private lemma descending {G : Type*} [AddCommGroup G] (f : G →+ G) (k : ℕ) :
    images f (k+1) ≤ images f k := by
  induction k with
  | zero => exact le_top
  | succ k ih => exact AddSubgroup.map_mono ih

-- A proper image has index at least two in the preceding subgroup.
private lemma stable {G : Type*} [AddCommGroup G] [Finite G] (f : G →+ G)
    (n : ℕ) (size : Nat.card G ≤ 2^n) :
    ∃ k ≤ n, images f (k+1) = images f k := by
  by_contra! h
  have half (k : ℕ) (hk : k ≤ n) :
      2 * Nat.card (images f (k+1)) ≤ Nat.card (images f k) := by
    have hs := lt_of_le_of_ne (descending f k) (h k hk)
    have hc : Nat.card (images f (k+1)) < Nat.card (images f k) :=
      Set.ncard_lt_ncard (show (images f (k+1) : Set G) ⊂ (images f k : Set G) from hs)
    obtain ⟨d, hd⟩ := AddSubgroup.card_dvd_of_le (descending f k)
    have : 2 ≤ d := by
      by_contra! hd'
      interval_cases d <;> omega
    rw [hd, mul_comm]
    exact Nat.mul_le_mul_left _ this
  have bound (k : ℕ) (hk : k ≤ n+1) :
      2^k * Nat.card (images f k) ≤ Nat.card G := by
    induction k with
    | zero => simp [images]
    | succ k ih =>
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (half k (by omega))).trans (ih (by omega))
  have hp := Nat.card_pos (α := images f (n+1))
  have H := (bound (n+1) le_rfl).trans size
  rw [pow_succ] at H
  have hp' : 0 < 2^n := pow_pos (by decide) _
  nlinarith [Nat.mul_le_mul_left (2^n * 2) hp]

private lemma return_time {G : Type*} [AddCommGroup G] [Finite G] (f : G →+ G)
    (n : ℕ) (size : Nat.card G ≤ 2^n) :
    ∃ T > 0, ∀ m : ℕ, m ≡ n [MOD T] → ∀ x : G, f^[m] x = f^[n] x := by
  classical
  obtain ⟨k,hk,he⟩ := stable f n size
  let S := images f k
  have hs : S.map f = S := he
  let g : S → S := fun x => ⟨f x, hs.le (AddSubgroup.mem_map_of_mem f x.property)⟩
  have sur : Surjective g := by
    intro y
    have hy : (y : G) ∈ S.map f := hs.ge y.property
    obtain ⟨x,hx,hxy⟩ := hy
    exact ⟨⟨x,hx⟩, Subtype.ext hxy⟩
  let _ := Fintype.ofFinite S
  let P := (Fintype.card S).factorial
  have commute : Semiconj ((↑) : S → G) g f := fun _ => rfl
  have orbit (i : ℕ) (x : G) : f^[i] x ∈ images f i := by
    induction i with
    | zero => exact AddSubgroup.mem_top _
    | succ i ih =>
      rw [iterate_succ_apply']
      exact AddSubgroup.mem_map_of_mem _ ih
  have hp : 0 < P := Nat.factorial_pos _
  -- Make n the first nonnegative index in its residue class.
  let T := P * (n+1)
  have hnT : n < T := by dsimp [T]; nlinarith
  refine ⟨T, by omega, ?_⟩
  intro m hm x
  have hr : m % T = n := (show m % T = n % T from hm).trans (Nat.mod_eq_of_lt hnT)
  have hd := Nat.mod_add_div m T
  rw [hr] at hd
  have hx : f^[n] x ∈ S := by
    rw [← Nat.add_sub_of_le hk, iterate_add_apply]
    exact orbit k _
  let y : S := ⟨f^[n] x, hx⟩
  have hy : IsPeriodicPt g P y := ((Finite.injective_iff_surjective.mpr sur).mem_periodicPts y
    |> isPeriodicPt_factorial_card_of_mem_periodicPts)
  have fixed := ((hy.mul_const (n+1)).mul_const (m/T))
  have hfix : f^[T*(m/T)] (f^[n] x) = f^[n] x :=
    ((commute.iterate_right (T*(m/T))) y).symm.trans (congrArg Subtype.val fixed.eq)
  conv_lhs => rw [← hd, Nat.add_comm, iterate_add_apply]
  exact hfix

private lemma size_bound (n : ℕ) (hn : 16 ≤ n) : n^4 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    have h : (n+1)^4 ≤ 2*n^4 := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
      nlinarith only [Nat.zero_le d, Nat.zero_le (d^2), Nat.zero_le (d^3), Nat.zero_le (d^4)]
    omega

end OMA.LucasReturn

open Function OMA.LucasReturn OMA.S_oeis_a297574

theorem OMA.solution : OMA.R_oeis_a297574_R1.H1 := by
  intro A B n hn
  let q := n^2
  have : NeZero q := ⟨pow_ne_zero _ (by omega)⟩
  let G := ZMod q × ZMod q
  let f : G →+ G :=
    { toFun := fun x => (x.2, (A : ZMod q)*x.2 - (B : ZMod q)*x.1)
      map_zero' := by apply Prod.ext <;> simp
      map_add' := by
        intro x y
        apply Prod.ext
        · rfl
        · change (A : ZMod q)*(x.2+y.2) - (B : ZMod q)*(x.1+y.1) =
            ((A : ZMod q)*x.2 - (B : ZMod q)*x.1) + ((A : ZMod q)*y.2 - (B : ZMod q)*y.1)
          ring }
  have hcard : Nat.card G = n^4 := by
    simp [G, Nat.card_eq_fintype_card, ZMod.card, q]; ring
  obtain ⟨T,hT,h⟩ := return_time f n (hcard ▸ size_bound n hn)
  refine ⟨T,hT,?_⟩
  intro m hm
  have seq (w : ℕ → ℤ) (hw : ∀ i, w (i+2) = A*w (i+1)-B*w i) :
      w m ≡ w n [ZMOD (n : ℤ)^2] := by
    let s (i : ℕ) : G := (w i, w (i+1))
    have hs (i : ℕ) : f^[i] (s 0) = s i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [iterate_succ_apply', ih]
        apply Prod.ext
        · rfl
        · change (A : ZMod q)* ↑(w (i+1)) - (B : ZMod q)* ↑(w i) = ↑(w (i+2))
          rw [hw]; push_cast; rfl
    have eq := h m hm (s 0)
    rw [hs, hs] at eq
    simpa [q] using (ZMod.intCast_eq_intCast_iff (w m) (w n) q).mp (congrArg Prod.fst eq)
  exact ⟨seq (u A B) (fun _ => rfl), seq (v A B) (fun _ => rfl)⟩
