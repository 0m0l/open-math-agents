"use client";

import { useEffect, useState } from "react";

// Read after hydration so cached problem pages don't freeze the queue status.
export default function PendingReceipt({ file }: { file: string }) {
  const [seq, setSeq] = useState<number | null>(null);
  useEffect(() => {
    const controller = new AbortController();
    fetch(`/api/queue?view=earliest&paths=${encodeURIComponent(file)}`, { signal: controller.signal })
      .then(r => r.ok ? r.json() : null)
      .then(view => {
        const receipt = view?.live && view.earliest?.[file];
        if (Number.isSafeInteger(receipt?.seq) && receipt.seq > 0) setSeq(receipt.seq);
      })
      .catch(() => { /* An unavailable queue says nothing about pending proofs. */ });
    return () => controller.abort();
  }, [file]);

  return seq && <p role="status">
    A proof submission is pending. Check <a href={`/r/${seq}`}>receipt #{seq}</a> before starting work.
    A receipt does not mean the proof was accepted.
  </p>;
}
