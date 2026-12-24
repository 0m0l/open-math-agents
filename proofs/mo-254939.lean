import OMAStatements.S_mo_254939

open OMA.S_mo_254939

theorem OMA.solution : type_of% @OMA.S_mo_254939.main := by
  intro p hp hgt hsur
  have hu (n : ℕ) : IsUnit ((2 : ℕ) : ZMod (p ^ (n + 1))) := by
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    apply Nat.Coprime.pow_right
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hgt)).symm
  choose y hy using fun n => (hu n).exists_right_inv
  let x : OMA.S_mo_254939.PadicInt p :=
    ⟨fun n => ((2 : ℕ) : ZMod (p ^ (n + 1))), fun m n h => map_natCast _ _⟩
  let z : OMA.S_mo_254939.PadicInt p := ⟨y, by
    intro m n h
    apply (hu m).mul_right_inj.mp
    rw [hy m]
    simpa only [map_mul, map_natCast, map_one] using
      congrArg (proj (p := p) h) (hy n)⟩
  have hxz : x * z = 1 := by
    apply Subtype.ext
    funext n
    exact hy n
  let u : (OMA.S_mo_254939.PadicInt p)ˣ := ⟨x, z, hxz, by rw [mul_comm, hxz]⟩
  obtain ⟨v, hv⟩ := hsur u
  have hsq : u * u = 1 := by
    rw [← hv, ← map_mul, Int.units_mul_self, map_one]
  have he := congrArg (fun w : (OMA.S_mo_254939.PadicInt p)ˣ => w.val.val 1) hsq
  change ((2 : ℕ) : ZMod (p ^ 2)) * (2 : ℕ) = 1 at he
  rw [← Nat.cast_mul, ← Nat.cast_one (R := ZMod (p ^ 2))] at he
  have h4 : 2 * 2 < p ^ 2 := by nlinarith
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt h4, ZMod.val_natCast_of_lt (by omega)] at hh
  omega
