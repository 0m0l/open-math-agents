import OMAStatements.S_mo_334687

/-! Binary runs and the canonical shift for MathOverflow 334687.
Dimiter Skordev's 2019 comment on the original question characterizes the
permissible shifts of an odd core. H1 uses the largest possible shift.
H2 asks for explicitly evaluated run lengths satisfying one divisibility test.
Each pair (u,v) denotes u+1 ones followed by v+1 zeros, from low to high.
The gap after the last block has no effect. -/

namespace OMA.R_mo_334687_R1
open OMA.S_mo_334687

def H1 : Prop :=
  ∀ m : ℕ, Odd m → ((∃ a : ℕ, 2^a*m ∣ f (2^a*m)) ↔
    m ∣ 3^(padicValNat 2 (f m)) * f m)

def H2 : Prop :=
  let blocks := fun (b : ℕ) (l : List (ℕ × ℕ)) =>
    l.foldr (fun p n => (fun x : ℕ => 1+b*x)^[p.1+1] (b^(p.2+1)*n)) 0
  ∀ R : ℕ, ∃ l : List (ℕ × ℕ), R < l.length ∧
    blocks 2 l ∣ 3^(padicValNat 2 (blocks 3 l)) * blocks 3 l

theorem read_zero : f 0 = 0 := by simp [f]

private theorem read_double (n : ℕ) : f (2*n) = 3*f n := by
  by_cases hn : n = 0
  · simp [hn, read_zero]
  · have h := Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr hn)
    simp only [Nat.zero_add] at h
    simp [f, h, Nat.ofDigits_cons]

private theorem read_last_one (n : ℕ) : f (1+2*n) = 1+3*f n := by
  have h := Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))
  simp only [f, h, Nat.ofDigits_cons]

theorem read_shift (a m : ℕ) : f (2^a*m) = 3^a*f m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', pow_succ', mul_assoc, read_double, ih, mul_assoc]

private theorem odd_read_pos {m : ℕ} (hm : Odd m) : 0 < f m := by
  obtain ⟨k,hk⟩ := hm
  rw [show m = 1+2*k by omega, read_last_one]
  omega

private theorem shift_bound {m a : ℕ} (h : 2^a*m ∣ f (2^a*m)) : 2^a ∣ f m := by
  rw [read_shift] at h
  have co : Nat.Coprime (2^a) (3^a) := ((show Nat.Coprime 2 3 by decide).pow_left a).pow_right a
  exact co.dvd_of_dvd_mul_left ((dvd_mul_right _ _).trans h)

theorem canonical_shift : H1 := by
  intro m hm
  constructor
  · rintro ⟨a,ha⟩
    have hav := (Nat.pow_dvd_iff_le_padicValNat (by decide : (2:ℕ)≠1)
      (odd_read_pos hm).ne').mp (shift_bound ha)
    rw [read_shift] at ha
    exact ((dvd_mul_left _ _).trans ha).trans
      (mul_dvd_mul_right (pow_dvd_pow 3 hav) (f m))
  · intro h
    let v := padicValNat 2 (f m)
    refine ⟨v, ?_⟩
    rw [read_shift]
    apply (hm.coprime_two_left.pow_left v).mul_dvd_of_dvd_of_dvd _ h
    exact (pow_padicValNat_dvd : 2^v ∣ f m).trans (dvd_mul_left _ _)

private theorem read_ones (k n : ℕ) :
    f ((fun x : ℕ => 1+2*x)^[k] n) = (fun x : ℕ => 1+3*x)^[k] (f n) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', read_last_one, ih]

private theorem ones_ge (k n : ℕ) : n ≤ (fun x : ℕ => 1+2*x)^[k] n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; omega

theorem read_blocks :
    let blocks := fun (b : ℕ) (l : List (ℕ × ℕ)) =>
      l.foldr (fun p n => (fun x : ℕ => 1+b*x)^[p.1+1] (b^(p.2+1)*n)) 0
    ∀ l, f (blocks 2 l) = blocks 3 l ∧ l.length ≤ blocks 2 l ∧
      (l ≠ [] → Odd (blocks 2 l)) := by
  intro blocks l
  induction l with
  | nil => exact ⟨read_zero, le_rfl, fun h => (h rfl).elim⟩
  | cons p l ih =>
    rcases p with ⟨u,v⟩
    obtain ⟨hr,hl,_⟩ := ih
    have eval (b : ℕ) : blocks b ((u,v)::l) =
        (fun x : ℕ => 1+b*x)^[u+1] (b^(v+1)*blocks b l) := rfl
    rw [eval, eval, read_ones, read_shift, hr]
    have hg : blocks 2 l ≤ 2^(v+1)*blocks 2 l :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h' := ones_ge u (2^(v+1)*blocks 2 l)
    simp only [List.length_cons, Function.iterate_succ_apply']
    exact ⟨True.intro, by omega, fun _ => ⟨_, Nat.add_comm _ _⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_334687.main := by
  intro h1 h2
  let blocks := fun (b : ℕ) (l : List (ℕ × ℕ)) =>
    l.foldr (fun p n => (fun x : ℕ => 1+b*x)^[p.1+1] (b^(p.2+1)*n)) 0
  change ∀ R : ℕ, ∃ l : List (ℕ × ℕ), R < l.length ∧
    blocks 2 l ∣ 3^(padicValNat 2 (blocks 3 l)) * blocks 3 l at h2
  apply Set.infinite_of_forall_exists_gt
  intro R
  obtain ⟨l,hR,hd⟩ := h2 R
  obtain ⟨hr,hl,ho⟩ := read_blocks l
  change f (blocks 2 l) = blocks 3 l at hr
  change l.length ≤ blocks 2 l at hl
  change l ≠ [] → Odd (blocks 2 l) at ho
  have hn : l ≠ [] := by rintro rfl; simp at hR
  rw [← hr] at hd
  obtain ⟨a,ha⟩ := (h1 _ (ho hn)).mpr hd
  have hbig := (hR.trans_le hl).trans_le
    (Nat.le_mul_of_pos_left (blocks 2 l) (show 0 < 2^a by positivity))
  exact ⟨_, ⟨by omega, ha⟩, hbig⟩

end OMA.R_mo_334687_R1
