import OMAStatements.S_oeis_a248108

/-!
Specialize David Rusin's parametrization of rational triangles of fixed area,
equation (3) in *Rational Triangles with Equal Area* (1998), to C = -1.
Clearing denominators gives integer sides. Choosing the parameter divisible
by six makes them primitive and yields unbounded square areas.
https://nyjm.albany.edu/j/1998/4-1.html
-/

open OMA.S_oeis_a248108

-- Same family with y + 1 = (6(N+1))^4 written as an explicit polynomial in N, so Heron is one ring call;
-- the gcd divides c and a + b - c = 216 (y+1)^2, hence (y+1)^3, which is coprime to c = (y+1) X + 1.
theorem OMA.solution : type_of% @OMA.S_oeis_a248108.main := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨y, hy⟩ : ∃ y, y = 1296*N*(N+2)*(N^2+2*N+2)+1295 := ⟨_, rfl⟩
  refine ⟨(1296*(N+1)^3*(4*y+5)*(2*y+1))^2, ⟨⟨?_, 12*(y+1)*(y+2)*(4*y+5), (y+1)^2*(16*y+112)+1, (y+1)*(64*y^2+68*y+16)+1, ?_, ?_, ?_, ?_, ?_, ?_, Nat.eq_one_of_dvd_coprimes (a := (y+1)^3) (by simp) (((Nat.dvd_add_right (Nat.gcd_dvd_right _ _) (c := 216*(y+1)^2)).1 (by convert Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) using 1; ring)).trans ⟨6*(N+1)^4, by subst hy; ring⟩) (Nat.gcd_dvd_right _ _), by subst hy; push_cast; ring⟩, _, sq _⟩, ?_⟩
  all_goals ring_nf; omega
