/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.OracleAlgorithms
public import NLAlib.Matrix.Factorizations.SpectralExecution

/-!
# Shared local spectral kernels for low-rank algorithms

## Main results

The low-rank routines use `NLAlib.SpectralKernels.pseudoinverse_writes`
and `NLAlib.SpectralKernels.truncate_writes` from the matrix layer.
-/

@[expose] public section

namespace NLAlib.LowRank.Oracle

export NLAlib.SpectralKernels (ExactLocal Stored thin exactLocal_of_contracts transpose_writes
  product_writes svd_writes pseudoinverse_writes truncate_writes)

namespace Stored

export NLAlib.SpectralKernels.Stored (of_get get keep extend)

end Stored

end NLAlib.LowRank.Oracle
