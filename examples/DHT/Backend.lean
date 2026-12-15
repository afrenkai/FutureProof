module

public import FutureProof.Math.Backend

@[expose] public section

namespace DHT.Backend

theorem log_generator_cancel (h ht hx hxx drift volatility : ℝ)
    (nonzero : h ≠ 0) (harmonic : ht + drift * hx + volatility ^ 2 / 2 * hxx = 0) :
    ht / h + drift * (hx / h) +
        volatility ^ 2 / 2 * (hxx / h - (hx / h) ^ 2) =
      -(volatility * hx / h) ^ 2 / 2 := by
  field_simp [nonzero] at harmonic ⊢
  grind

end DHT.Backend
