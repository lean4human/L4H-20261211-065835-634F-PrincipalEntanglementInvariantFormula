import Mathlib
import Target

private def d3_634F : Fin 3 → ℕ := ![2, 4, 4]
private def d4_634F : Fin 4 → ℕ := ![2, 4, 4, 1]

private abbrev Coord3_634F := ∀ i : Fin 3, Fin (d3_634F i)
private abbrev Coord4_634F := ∀ i : Fin 4, Fin (d4_634F i)

private lemma fin_one_eq_634F (a b : Fin (d4_634F 3)) : a = b := by
  apply Fin.ext
  have ha : a.val < 1 := a.isLt
  have hb : b.val < 1 := b.isLt
  omega

private def lift634F (y : Coord3_634F) : Coord4_634F
  | ⟨0, _⟩ => y 0
  | ⟨1, _⟩ => y 1
  | ⟨2, _⟩ => y 2
  | ⟨3, _⟩ => ⟨0, by change 0 < 1; decide⟩

private def drop634F (x : Coord4_634F) : Coord3_634F
  | ⟨0, _⟩ => x 0
  | ⟨1, _⟩ => x 1
  | ⟨2, _⟩ => x 2

private lemma drop_lift_634F (y : Coord3_634F) : drop634F (lift634F y) = y := by
  funext i
  fin_cases i <;> rfl

private lemma lift_drop_634F (x : Coord4_634F) : lift634F (drop634F x) = x := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact fin_one_eq_634F _ _

private def equiv634F : Coord3_634F ≃ Coord4_634F where
  toFun := lift634F
  invFun := drop634F
  left_inv := drop_lift_634F
  right_inv := lift_drop_634F

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  rcases h with ⟨hfirst, _, hthird⟩
  have h1 := hfirst d3_634F (by intro i; fin_cases i <;> decide) 0 1 2
    (by decide) (by decide) (by decide) (by rfl)
  have h3 := hthird 4 d4_634F (by decide) (by intro i; fin_cases i <;> decide)
  dsimp only at h1 h3
  have hgen :
      ((Finset.univ : Finset (Fin 4)).prod d4_634F) + 4 -
        ((Finset.univ : Finset (Fin 4)).sum (fun i => d4_634F i ^ 2) + 1) = 0 := by
    decide
  rw [hgen] at h3
  have hcond : (if d3_634F 1 = d3_634F 2 then d3_634F 1 - 3 else 0) = 1 := by decide
  rw [hcond] at h1
  rcases h3.1 with ⟨v4, hv4⟩
  let v3 : Coord3_634F → ℂ := fun y => v4 (lift634F y)
  let joint3 : (Coord3_634F → ℂ) →ₗ[ℂ] (∀ i : Fin 3, Fin (d3_634F i) → Fin (d3_634F i) → ℂ) :=
    LinearMap.pi fun (i : Fin 3) =>
      LinearMap.pi fun (a : Fin (d3_634F i)) =>
        LinearMap.pi fun (b : Fin (d3_634F i)) =>
          (Finset.univ : Finset Coord3_634F).sum fun x =>
            if x i = b then
              v3 (fun j =>
                if h : j = i then
                  cast (congrArg (fun k : Fin 3 => Fin (d3_634F k)) h.symm) a
                else x j) • (LinearMap.proj x : (Coord3_634F → ℂ) →ₗ[ℂ] ℂ)
            else 0
  let joint4 : (Coord4_634F → ℂ) →ₗ[ℂ] (∀ i : Fin 4, Fin (d4_634F i) → Fin (d4_634F i) → ℂ) :=
    LinearMap.pi fun (i : Fin 4) =>
      LinearMap.pi fun (a : Fin (d4_634F i)) =>
        LinearMap.pi fun (b : Fin (d4_634F i)) =>
          (Finset.univ : Finset Coord4_634F).sum fun x =>
            if x i = b then
              v4 (fun j =>
                if h : j = i then
                  cast (congrArg (fun k : Fin 4 => Fin (d4_634F k)) h.symm) a
                else x j) • (LinearMap.proj x : (Coord4_634F → ℂ) →ₗ[ℂ] ℂ)
            else 0
  have hv3 : 1 ≤ Module.finrank ℂ (LinearMap.ker joint3) := h1.2 v3
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker joint3) := by omega
  have : Nontrivial (LinearMap.ker joint3) := Module.nontrivial_of_finrank_pos hpos
  rcases exists_ne (0 : LinearMap.ker joint3) with ⟨⟨w3, hw3ker⟩, hw3ne⟩
  have hw3_ne_zero : w3 ≠ 0 := by
    intro h0
    apply hw3ne
    exact Subtype.ext h0
  let w4 : Coord4_634F → ℂ := fun x => w3 (drop634F x)
  have hw4_ne_zero : w4 ≠ 0 := by
    intro h0
    apply hw3_ne_zero
    funext y
    have hy := congr_fun h0 (lift634F y)
    simpa [w4, drop_lift_634F] using hy
  have hker4_bot : LinearMap.ker joint4 = ⊥ :=
    Submodule.finrank_eq_zero.mp hv4
  have h3zero : ∀ (i3 : Fin 3) (a3 b3 : Fin (d3_634F i3)),
      (Finset.univ : Finset Coord3_634F).sum (fun y =>
        if y i3 = b3 then
          v3 (fun j =>
            if h : j = i3 then
              cast (congrArg (fun k : Fin 3 => Fin (d3_634F k)) h.symm) a3
            else y j) * w3 y
        else 0) = 0 := by
    intro i3 a3 b3
    have hk := congr_fun (congr_fun (congr_fun (LinearMap.mem_ker.mp hw3ker) i3) a3) b3
    simp only [joint3, LinearMap.pi_apply, LinearMap.sum_apply, Pi.zero_apply] at hk
    refine Eq.trans ?_ hk
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> simp
  have hw4_mem : w4 ∈ LinearMap.ker joint4 := by
    rw [LinearMap.mem_ker]
    funext i a b
    simp only [joint4, LinearMap.pi_apply, LinearMap.sum_apply, Pi.zero_apply]
    have hterm :
        (Finset.univ : Finset Coord4_634F).sum (fun x =>
          (if x i = b then
            v4 (fun j =>
              if h : j = i then
                cast (congrArg (fun k : Fin 4 => Fin (d4_634F k)) h.symm) a
              else x j) • (LinearMap.proj x : (Coord4_634F → ℂ) →ₗ[ℂ] ℂ)
          else 0) w4) =
        (Finset.univ : Finset Coord4_634F).sum (fun x =>
          if x i = b then
            v4 (fun j =>
              if h : j = i then
                cast (congrArg (fun k : Fin 4 => Fin (d4_634F k)) h.symm) a
              else x j) * w4 x
          else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    rw [hterm]
    fin_cases i
    · dsimp only
      rw [← Equiv.sum_comp equiv634F]
      refine Eq.trans ?_ (h3zero 0 a b)
      apply Finset.sum_congr rfl
      intro y _
      have hfun : (fun j : Fin 4 =>
          if h : j = ⟨0, by decide⟩ then
            cast (congrArg (fun k : Fin 4 => Fin (d4_634F k)) h.symm) a
          else equiv634F y j) =
          lift634F (fun j : Fin 3 =>
            if h : j = 0 then
              cast (congrArg (fun k : Fin 3 => Fin (d3_634F k)) h.symm) a
            else y j) := by
        funext j; fin_cases j <;> rfl
      rw [hfun]
      simp only [equiv634F, Equiv.coe_fn_mk, v3, w4, drop_lift_634F, lift634F]; rfl
    · dsimp only
      rw [← Equiv.sum_comp equiv634F]
      refine Eq.trans ?_ (h3zero 1 a b)
      apply Finset.sum_congr rfl
      intro y _
      have hfun : (fun j : Fin 4 =>
          if h : j = ⟨1, by decide⟩ then
            cast (congrArg (fun k : Fin 4 => Fin (d4_634F k)) h.symm) a
          else equiv634F y j) =
          lift634F (fun j : Fin 3 =>
            if h : j = 1 then
              cast (congrArg (fun k : Fin 3 => Fin (d3_634F k)) h.symm) a
            else y j) := by
        funext j; fin_cases j <;> rfl
      rw [hfun]
      simp only [equiv634F, Equiv.coe_fn_mk, v3, w4, drop_lift_634F, lift634F]; rfl
    · dsimp only
      rw [← Equiv.sum_comp equiv634F]
      refine Eq.trans ?_ (h3zero 2 a b)
      apply Finset.sum_congr rfl
      intro y _
      have hfun : (fun j : Fin 4 =>
          if h : j = ⟨2, by decide⟩ then
            cast (congrArg (fun k : Fin 4 => Fin (d4_634F k)) h.symm) a
          else equiv634F y j) =
          lift634F (fun j : Fin 3 =>
            if h : j = 2 then
              cast (congrArg (fun k : Fin 3 => Fin (d3_634F k)) h.symm) a
            else y j) := by
        funext j; fin_cases j <;> rfl
      rw [hfun]
      simp only [equiv634F, Equiv.coe_fn_mk, v3, w4, drop_lift_634F, lift634F]; rfl
    · dsimp only
      have htr :
          (Finset.univ : Finset Coord4_634F).sum (fun x =>
            if x ⟨3, by decide⟩ = b then
              v4 (fun j =>
                if h : j = ⟨3, by decide⟩ then
                  cast (congrArg (fun k : Fin 4 => Fin (d4_634F k)) h.symm) a
                else x j) * w4 x
            else 0) =
          (Finset.univ : Finset Coord3_634F).sum (fun y => v3 y * w3 y) := by
        rw [← Equiv.sum_comp equiv634F]
        apply Finset.sum_congr rfl
        intro y _
        have hxb : equiv634F y ⟨3, by decide⟩ = b := fin_one_eq_634F _ _
        simp only [hxb, ite_true]
        have hfun : (fun j : Fin 4 =>
            if h : j = ⟨3, by decide⟩ then
              cast (congrArg (fun k : Fin 4 => Fin (d4_634F k)) h.symm) a
            else equiv634F y j) = lift634F y := by
          funext j
          fin_cases j
          · rfl
          · rfl
          · rfl
          · exact fin_one_eq_634F _ _
        rw [hfun]
        simp [equiv634F, v3, w4, drop_lift_634F]
      rw [htr]
      have hpart :
          (Finset.univ : Finset Coord3_634F).sum (fun y => v3 y * w3 y) =
          (Finset.univ : Finset (Fin (d3_634F 0))).sum (fun a0 =>
            (Finset.univ : Finset Coord3_634F).sum (fun y =>
              if y 0 = a0 then
                v3 (fun j =>
                  if h : j = 0 then
                    cast (congrArg (fun k : Fin 3 => Fin (d3_634F k)) h.symm) a0
                  else y j) * w3 y
              else 0)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ite_true]
        have hfun : (fun j : Fin 3 =>
            if h : j = 0 then
              cast (congrArg (fun k : Fin 3 => Fin (d3_634F k)) h.symm) (y 0)
            else y j) = y := by
          funext j
          fin_cases j <;> rfl
        rw [hfun]
      rw [hpart]
      apply Finset.sum_eq_zero
      intro a0 _
      exact h3zero 0 a0 a0
  rw [hker4_bot, Submodule.mem_bot] at hw4_mem
  exact hw4_ne_zero hw4_mem
