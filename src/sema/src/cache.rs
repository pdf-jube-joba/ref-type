use sha2::{Digest, Sha256};
use std::path::PathBuf;

pub(crate) type Fingerprint = [u8; 32];
pub(crate) fn fingerprint(bytes: &[u8]) -> Fingerprint {
    Sha256::digest(bytes).into()
}

pub(crate) struct DiskCache {
    store: crate::artifact_store::ArtifactStore,
}
impl DiskCache {
    pub fn new(directory: PathBuf) -> Self {
        Self {
            store: crate::artifact_store::ArtifactStore::new(
                directory.join(crate::artifact_store::TYPED_CACHE_DIRECTORY),
            ),
        }
    }
    pub fn store(&self) -> &crate::artifact_store::ArtifactStore {
        &self.store
    }
    pub fn set_budget(&self, bytes: u64) {
        self.store.set_budget(bytes);
    }
}
