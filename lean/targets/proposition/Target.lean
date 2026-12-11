import Mathlib

def wishpool_target_prop : Prop :=
  let Coordinates := fun (n : ℕ) (d : Fin n → ℕ) => ∀ i : Fin n, Fin (d i)
  let jointNullity : (n : ℕ) → (d : Fin n → ℕ) → (Coordinates n d → ℂ) → ℕ :=
    fun n d v =>
      let State := Coordinates n d → ℂ
      let joint : State →ₗ[ℂ] (∀ i : Fin n, Fin (d i) → Fin (d i) → ℂ) :=
        LinearMap.pi fun (i : Fin n) =>
          LinearMap.pi fun (a : Fin (d i)) =>
            LinearMap.pi fun (b : Fin (d i)) =>
              (Finset.univ : Finset (Coordinates n d)).sum fun x =>
                if x i = b then
                  v (fun j =>
                    if h : j = i then
                      cast (congrArg (fun k : Fin n => Fin (d k)) h.symm) a
                    else x j) • (LinearMap.proj x : State →ₗ[ℂ] ℂ)
                else 0
      Module.finrank ℂ (LinearMap.ker joint)
  let hasPrincipalValue : (n : ℕ) → (d : Fin n → ℕ) → ℕ → Prop :=
    fun n d m =>
      (∃ v : Coordinates n d → ℂ, jointNullity n d v = m) ∧
        ∀ v : Coordinates n d → ℂ, m ≤ jointNullity n d v
  let generalValue : (n : ℕ) → (Fin n → ℕ) → ℕ :=
    fun n d =>
      ((Finset.univ : Finset (Fin n)).prod d) + n -
        ((Finset.univ : Finset (Fin n)).sum (fun i => d i ^ 2) + 1)
  (∀ d : Fin 3 → ℕ, (∀ i, 2 ≤ d i) →
    ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → d i = 2 →
      hasPrincipalValue 3 d (if d j = d k then d j - 3 else 0)) ∧
  (∀ d : Fin 3 → ℕ, (∀ i, 3 ≤ d i) →
    hasPrincipalValue 3 d (generalValue 3 d)) ∧
  (∀ (n : ℕ) (d : Fin n → ℕ), 4 ≤ n → (∀ i, 1 ≤ d i) →
    hasPrincipalValue n d (generalValue n d))
