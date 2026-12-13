module
public import Certificates.Kernel.Sporadic.ON2.Words
public import Certificates.Data.CFSGNative.Bridge.ONGPL
public section
namespace SymmetricSubgroupAsymptotics.ONPresentationOriginalWords
open CFSG.Sporadic.Bridge.ONGPL.Native CFSG.KS.Words
open CertificateChecks.KernelSpor CertificateChecks.KernelSpor.ON2

-- Exact original ON2.Assemble proof bodies, without importing that orbit owner.
theorem img_words : imgWords () = Array.ofFn (n := 7) fun k =>
    decW (IMW.WC k.val) (IMW.WL k.val) := by
  unfold imgWords
  rw [ONGI.eq]
  exact wordsK_sound imgOK

theorem surj_words : surjWords () = Array.ofFn (n := 2) fun k =>
    decW (SRW.WC k.val) (SRW.WL k.val) := by
  unfold surjWords
  rw [ONGS.eq]
  exact wordsK_sound surjOK

end SymmetricSubgroupAsymptotics.ONPresentationOriginalWords
end
